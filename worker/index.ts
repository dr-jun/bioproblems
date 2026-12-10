interface Env {
  ASSETS: { fetch: (req: Request | string) => Promise<Response> };
}

function fnv1aShard(problemId: string): string {
  const bytes = new TextEncoder().encode(problemId);
  let h = 0x811c9dc5;
  for (let i = 0; i < bytes.length; i++) {
    h ^= bytes[i];
    h = Math.imul(h, 0x01000193) >>> 0;
  }
  return (h & 0xff).toString(16).padStart(2, "0");
}

export default {
  async fetch(request: Request, env: Env): Promise<Response> {
    const url = new URL(request.url);
    const prefix = "/data/problems/";
    if (url.pathname.startsWith(prefix) && url.pathname.endsWith(".json")) {
      const rawId = decodeURIComponent(url.pathname.slice(prefix.length, -5));
      if (!/^[a-z0-9]+(-[a-z0-9]+)*$/.test(rawId)) {
        return new Response(JSON.stringify({ error: "Invalid problem id" }), {
          status: 400,
          headers: { "content-type": "application/json; charset=utf-8" },
        });
      }
      const shardHex = fnv1aShard(rawId);
      const shardRes = await env.ASSETS.fetch(new URL(`/data/shards/${shardHex}.json`, url.origin).toString());
      if (!shardRes.ok) {
        return new Response(JSON.stringify({ error: "Shard unavailable" }), {
          status: 502,
          headers: { "content-type": "application/json; charset=utf-8" },
        });
      }
      const shard = (await shardRes.json()) as Record<string, unknown>;
      const record = shard[rawId];
      if (!record) {
        return new Response(JSON.stringify({ error: "Problem not found", id: rawId }), {
          status: 404,
          headers: { "content-type": "application/json; charset=utf-8" },
        });
      }
      return new Response(JSON.stringify(record), {
        status: 200,
        headers: {
          "content-type": "application/json; charset=utf-8",
          "cache-control": "public, max-age=300",
          "access-control-allow-origin": "*",
        },
      });
    }
    return env.ASSETS.fetch(request);
  },
};
