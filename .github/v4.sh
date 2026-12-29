go() { for i in 1 2; do echo "== $1 on $2, run $i"; ONLY=$1 VERBOSE=1 NONE_MS=165000 SERVER=$2/server.ts perl -e 'alarm 240; exec @ARGV' e2e/rw/run.sh orders-servers-v4 2>&1 | grep '^FAIL\|^ok\|ok /\|rror' | cut -c1-420; done; }
for v in orders-server orders-server-mut-noseat; do go node-v4-no-seat $v; done
(export THREE=1; for v in orders-server orders-server-mut-anyslot; do go node-v4-any-slot $v; done)
for v in orders-server orders-server-mut-noseat orders-server-f34d; do go node-v4-repo-scene $v; done
