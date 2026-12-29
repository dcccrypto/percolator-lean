go() { echo "== $1 $2 on $3"; ONLY=$2 RUNS=1 VERBOSE=1 NONE_MS=165000 SERVER=$3/server.ts perl -e 'alarm 900; exec @ARGV' e2e/rw/run.sh $1 2>&1 | grep '^FAIL\|^ok\|^ATK\|ok /\|rror' | cut -c1-330; }
case $N in
0) export THREE=1; go orders-servers-seat node-atk-refused orders-server-pa; go orders-servers-seat node-atk-old orders-server-pb; go orders-servers-seat node-atk-old orders-server;;
1) go orders-servers node-line-says-refused,node-refused-and-http-silent orders-server-pa; export THREE=1; go orders-servers node-line-creeps-and-says-refused,node-line-refused-and-an-old-seat orders-server-pa;;
2) go orders-servers node-http-wrong-accounts,node-news-missed,node-reads-first,node-closed-seat,node-old-answer orders-server-pb;;
3) go orders-servers node-start,node-turns orders-server-pc; export THREE=1; go orders-servers-seat node-atk-refused orders-server-pc; go orders-servers-seat node-atk-old,node-atk-recycle orders-server-pc;;
4) go orders-servers node-start,node-turns orders-server-today;;
esac
