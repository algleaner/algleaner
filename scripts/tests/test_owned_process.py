# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

"""Actual-process regressions: cleanup must preserve other runs and stop descendants."""

import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest

ROOT=Path(__file__).resolve().parents[2]
HELPER=ROOT/"scripts/owned_process.py"


def running(pid):
    result=subprocess.run(["ps","-p",str(pid),"-o","stat="],capture_output=True,text=True)
    return result.returncode==0 and not result.stdout.strip().startswith("Z")


class OwnedProcessTests(unittest.TestCase):
    def setUp(self):
        self.directory=tempfile.TemporaryDirectory()
        self.records=[]

    def call(self,*args):
        return subprocess.run([sys.executable,str(HELPER),*map(str,args)],capture_output=True,text=True,timeout=15)

    def start(self,name):
        state=Path(self.directory.name)/(name+".json")
        log=Path(self.directory.name)/(name+".log")
        code=("import subprocess,sys,time; "
              "p=subprocess.Popen([sys.executable,'-c','import time; time.sleep(60)']); "
              "print(p.pid,flush=True); time.sleep(60)")
        result=self.call("start","--state",state,"--cwd",ROOT,"--log",log,
                         "--",sys.executable,"-c",code)
        self.assertEqual(result.returncode,0,result.stderr)
        data=json.loads(state.read_text())
        self.records.append((state,data))
        deadline=time.monotonic()+5
        while not log.read_text().strip() and time.monotonic()<deadline:
            time.sleep(0.05)
        child=int(log.read_text().strip().splitlines()[0])
        return state,data,child

    def tearDown(self):
        for state,data in self.records:
            self.call("stop","--state",state,"--token",data["token"])
        self.directory.cleanup()

    def test_stopping_one_run_leaves_identical_other_run_alive(self):
        first,a,child_a=self.start("first")
        second,b,child_b=self.start("second")
        self.assertEqual(self.call("owns","--state",first,"--token",a["token"],"--pid",child_a).returncode,0)
        self.assertNotEqual(self.call("owns","--state",first,"--token",a["token"],"--pid",child_b).returncode,0)
        result=self.call("stop","--state",first,"--token",a["token"])
        self.assertEqual(result.returncode,0,result.stderr)
        self.assertFalse(running(a["pid"]))
        self.assertFalse(running(child_a))
        self.assertTrue(running(b["pid"]))
        self.assertTrue(running(child_b))

    def test_wrong_token_or_changed_identity_never_kills_process(self):
        state,data,child=self.start("owned")
        result=self.call("stop","--state",state,"--token","different")
        self.assertNotEqual(result.returncode,0)
        self.assertTrue(running(child))
        state.write_text(json.dumps({**data,"started":"an earlier process"}))
        result=self.call("stop","--state",state,"--token",data["token"])
        self.assertNotEqual(result.returncode,0)
        self.assertTrue(running(child))
        state.write_text(json.dumps(data))

    def test_interrupted_driver_cleans_up_its_child(self):
        pidfile=Path(self.directory.name)/"driver-child"
        code=("import os,pathlib,time; "
              f"pathlib.Path({str(pidfile)!r}).write_text(str(os.getpid())); time.sleep(60)")
        supervisor=subprocess.Popen([sys.executable,str(HELPER),"run","--",sys.executable,"-c",code])
        try:
            deadline=time.monotonic()+5
            while not pidfile.exists() and time.monotonic()<deadline:
                time.sleep(0.05)
            child=int(pidfile.read_text())
            supervisor.send_signal(signal.SIGTERM)
            self.assertEqual(supervisor.wait(timeout=8),143)
            self.assertFalse(running(child))
        finally:
            if supervisor.poll() is None:
                supervisor.terminate()
                supervisor.wait(timeout=8)


if __name__=="__main__":
    unittest.main()
