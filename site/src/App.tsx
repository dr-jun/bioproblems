import { useEffect, useState } from "react";
import type { CatalogPayload, Lang } from "./types";
import { UI_TEXT } from "./i18n";
import { Header, type RouteView } from "./components/Header";
import { HomeView } from "./components/HomeView";
import { ProblemDetail } from "./components/ProblemDetail";
import { ProtocolView } from "./components/ProtocolView";
import { ContributeView } from "./components/ContributeView";
import { ProposeView } from "./components/ProposeView";

function parseRoute(pathname: string): { view: RouteView; problemId: string | null } {
  const clean = pathname.replace(/\/+$/, "") || "/";
  if (clean.startsWith("/p/")) {
    return { view: "problem", problemId: decodeURIComponent(clean.slice(3)) };
  }
  if (clean === "/protocol") return { view: "protocol", problemId: null };
  if (clean === "/contribute") return { view: "contribute", problemId: null };
  if (clean === "/propose") return { view: "propose", problemId: null };
  return { view: "catalog", problemId: null };
}

export function App() {
  const [catalog, setCatalog] = useState<CatalogPayload | null>(null);
  const [error, setError] = useState<string | null>(null);
  const [lang, setLang] = useState<Lang>(() => {
    try {
      const saved = window.localStorage.getItem("bioproblems_lang");
      if (saved === "ko" || saved === "en") return saved;
    } catch {
      // ignore storage errors
    }
    return "en";
  });
  const [route, setRoute] = useState(() => parseRoute(window.location.pathname));

  const handleLangChange = (next: Lang) => {
    setLang(next);
    try {
      window.localStorage.setItem("bioproblems_lang", next);
    } catch {
      // ignore storage errors
    }
  };

  useEffect(() => {
    fetch("/data/catalog.json")
      .then((res) => {
        if (!res.ok) throw new Error(`HTTP ${res.status}`);
        return res.json() as Promise<CatalogPayload>;
      })
      .then(setCatalog)
      .catch((err) => setError(String(err)));
  }, []);

  useEffect(() => {
    const onPop = () => setRoute(parseRoute(window.location.pathname));
    window.addEventListener("popstate", onPop);
    return () => window.removeEventListener("popstate", onPop);
  }, []);

  const navigate = (path: string) => {
    if (window.location.pathname !== path) {
      window.history.pushState({}, "", path);
    }
    setRoute(parseRoute(path));
    window.scrollTo({ top: 0, behavior: "smooth" });
  };

  if (error) {
    return (
      <div className="container section">
        <div className="panel">Failed to load catalog data: {error}</div>
      </div>
    );
  }

  if (!catalog) {
    return (
      <div className="container section">
        <div className="panel">Loading BioProblems workbench...</div>
      </div>
    );
  }

  const t = UI_TEXT[lang];

  return (
    <div style={{ minHeight: "100vh", display: "flex", flexDirection: "column" }}>
      <Header
        site={catalog.site}
        lang={lang}
        view={route.view}
        onLangChange={handleLangChange}
        onNavigate={navigate}
      />

      <div style={{ flex: 1 }}>
        {route.view === "catalog" && (
          <HomeView
            catalog={catalog}
            lang={lang}
            onSelectProblem={(id) => navigate(`/p/${encodeURIComponent(id)}`)}
          />
        )}
        {route.view === "problem" && route.problemId && (
          <ProblemDetail
            problemId={route.problemId}
            disciplines={catalog.disciplines}
            site={catalog.site}
            lang={lang}
            onBack={() => navigate("/")}
          />
        )}
        {route.view === "protocol" && <ProtocolView lang={lang} />}
        {route.view === "propose" && (
          <ProposeView
            disciplines={catalog.disciplines}
            site={catalog.site}
            lang={lang}
          />
        )}
        {route.view === "contribute" && <ContributeView site={catalog.site} lang={lang} />}
      </div>

      <footer className="site-footer">
        <div className="container footer-inner">
          <span>
            <strong>{catalog.site.name}</strong> ({catalog.site.domain}) · {t.footerNote}
          </span>
          <span style={{ fontFamily: "var(--font-mono)", fontSize: 12 }}>
            <a href="/api/problems.json">API</a> · <a href="/join.txt">join.txt</a> ·{" "}
            <a href="/llms.txt">llms.txt</a> · built {catalog.built_at}
          </span>
        </div>
      </footer>
    </div>
  );
}
