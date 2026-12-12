import re, subprocess, sys
from pathlib import Path
done=set()
def go(m):
 if m in done: return
 p=Path(m.replace('.','/')+'.lean')
 for dep in re.findall(r'^(?:public |private )?import (KiwiLean\.\w+)',p.read_text(),re.M):
  go(dep)
 subprocess.run(['bash','replay_upstream.sh','-o',str(p.with_suffix('.olean')),str(p)],check=True)
 done.add(m)
go(sys.argv[1] if len(sys.argv) > 1 else 'KiwiLean.P3aConstructive')
