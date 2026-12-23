#!/bin/bash
# build-comp.sh compile|certify [names...] : our add-ons in w/comp (or $COMP) on the pin that src/percolator-lean-a653dcf links to. Logs in $CLOG.
# All modules compile in one parallel lake call; certification runs CERTIFY_JOBS (default 2) at a time.
export PATH=$HOME/.elan/bin:$PATH
export D=$(cd "$(dirname "$0")/.." && pwd); WC=${COMP:-$D/w/comp}; export CLOG=${CLOG:-$D/logs} C=$WC/companions PIN=$WC/src/percolator-lean-a653dcf; MODE=$1; shift
A=${*:-Launcher PositionCustody FeedRelay BetaGate RiskController LongTailVault BufferTranche PushFeed EarnTranche}
export L=$PIN/.lake/packages/lean-svm/.lake/build
M=(); E=0; for m in $A; do if [ $m = EarnTranche ]; then E=1; else M+=(Companions.$m); fi; done
if [ ${#M[@]} -gt 0 ]; then (cd $C && lake build "${M[@]}" > $CLOG/comp-all.log 2>&1); echo "COMPILE companions exit=$?"; fi
if [ $E = 1 ]; then (cd $C/earn-tranche && lake build Companions.EarnTranche > $CLOG/comp-earn.log 2>&1); echo "COMPILE EarnTranche exit=$?"; fi
[ $MODE = certify ] || exit 0
printf '%s\n' $A | xargs -P ${CERTIFY_JOBS:-2} -n 1 bash $D/bin/cert-one.sh
