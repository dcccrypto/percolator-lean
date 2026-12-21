# Monitor image: no npm install, no dependencies. Build from the repo root:  docker build -f ops/deploy-examples/Dockerfile -t percolator-monitor .
FROM node:22-alpine
WORKDIR /app
COPY ops/package.json ops/package.json
COPY ops/lib ops/lib
COPY ops/monitor ops/monitor
COPY ops/deploy-examples/run-monitor.sh ops/deploy-examples/run-monitor.sh
RUN adduser -D -u 10001 monitor && mkdir -p /state && chown monitor /state
USER monitor
ENV MONITOR_STATE_FILE=/state/state.json MONITOR_HEARTBEAT_FILE=/state/heartbeat.json MONITOR_FORMAT=text
# a loop instead of cron inside the container (free-tier hosts: Fly.io machines, Railway, a small VM). Secrets arrive as env or mounted files.
CMD ["sh", "-c", "while true; do /app/ops/deploy-examples/run-monitor.sh || true; sleep ${MONITOR_INTERVAL_SEC:-60}; done"]
