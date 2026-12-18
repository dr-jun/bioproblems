import { useEffect, useState } from "react";
import type { CatalogPayload, Lang } from "./types";
import { UI_TEXT } from "./i18n";
import { Header, type RouteView } from "./components/Header";
import { HomeView } from "./components/HomeView";
import { BiologistsGuideView } from "./components/BiologistsGuideView";
import { AtlasView } from "./components/AtlasView";
import { ProblemDetail } from "./components/ProblemDetail";
import { ProtocolView } from "./components/ProtocolView";
import { ContributeView } from "./components/ContributeView";
import { ProposeView } from "./components/ProposeView";
import { JoinView } from "./components/JoinView";
import { CommandPalette } from "./components/CommandPalette";
import { fetchBootstrapStats } from "./lib/problemLoader";

function parseRoute(pathname: string): { view: RouteView; problemId: string | null } {
  const clean = pathname.replace(/\/+$/, "") || "/";
  if (clean.startsWith("/p/")) {
    return { view: "problem", problemId: decodeURIComponent(clean.slice(3)) };
  }
  if (clean === "/biologists") return { view: "biologists", problemId: null };
  if (clean === "/atlas") return { view: "atlas", problemId: null };
  if (clean === "/join") return { view: "join", problemId: null };
  if (clean === "/protocol") return { view: "protocol", problemId: null };
  if (clean === "/contribute") return { view: "contribute", problemId: null };
  if (clean === "/propose") return { view: "propose", problemId: null };
  return { view: "workbench", problemId: null };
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
  const [theme, setTheme] = useState<"dark" | "light">(() =>
    document.documentElement.classList.contains("dark") ? "dark" : "light"
  );
  const [route, setRoute] = useState(() => parseRoute(window.location.pathname));
  const [workbenchDisc, setWorkbenchDisc] = useState<string>("all");
  const [searchOpen, setSearchOpen] = useState(false);

  const handleLangChange = (next: Lang) => {
    setLang(next);
    try {
      window.localStorage.setItem("bioproblems_lang", next);
    } catch {
      // ignore
    }
  };

  const handleThemeToggle = () => {
    setTheme((prev) => {
      const next = prev === "dark" ? "light" : "dark";
      document.documentElement.classList.toggle("dark", next === "dark");
      try {
        window.localStorage.setItem("bioproblems:theme", next);
      } catch {
        // ignore
      }
      return next;
    });
  };

  useEffect(() => {
    fetchBootstrapStats()
      .then(setCatalog)
      .catch((err) => setError(String(err)));
  }, []);

  useEffect(() => {
    const onPop = () => setRoute(parseRoute(window.location.pathname));
    window.addEventListener("popstate", onPop);
    return () => window.removeEventListener("popstate", onPop);
  }, []);

  useEffect(() => {
    const onKey = (e: KeyboardEvent) => {
      if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === "k") {
        e.preventDefault();
        setSearchOpen((v) => !v);
      } else if (
        e.key === "/" &&
        !(e.target instanceof HTMLInputElement) &&
        !(e.target instanceof HTMLTextAreaElement) &&
        !(e.target instanceof HTMLSelectElement)
      ) {
        e.preventDefault();
        setSearchOpen(true);
      }
    };
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  }, []);

  const navigate = (path: string) => {
    if (window.location.pathname !== path) {
      window.history.pushState({}, "", path);
    }
    setRoute(parseRoute(path));
    window.scrollTo({ top: 0, behavior: "smooth" });
  };

  const jumpToDiscipline = (discId: string) => {
    setWorkbenchDisc(discId);
    navigate("/");
  };

  if (error) {
    return (
      <div className="mx-auto max-w-2xl px-4 py-16">
        <div className="bg-card rounded-xl p-6 text-[13.5px] text-foreground">
          Failed to load BioProblems catalog data: {error}
        </div>
      </div>
    );
  }

  if (!catalog) {
    return (
      <div className="mx-auto max-w-2xl px-4 py-16">
        <div className="bg-card rounded-xl p-6 text-[13.5px] text-muted-foreground">
          Loading BioProblems workbench...
        </div>
      </div>
    );
  }

  const t = UI_TEXT[lang];

  return (
    <div className="flex min-h-screen flex-col">
      <Header
        site={catalog.site}
        stats={catalog.stats}
        lang={lang}
        theme={theme}
        view={route.view}
        onLangChange={handleLangChange}
        onThemeToggle={handleThemeToggle}
        onOpenSearch={() => setSearchOpen(true)}
        onNavigate={navigate}
      />

      <div className="flex-1">
        {route.view === "workbench" && (
          <HomeView
            catalog={catalog}
            lang={lang}
            initialDiscipline={workbenchDisc}
            onSelectProblem={(id) => navigate(`/p/${encodeURIComponent(id)}`)}
            onOpenAtlas={() => navigate("/atlas")}
            onOpenBiologists={() => navigate("/biologists")}
            onOpenPropose={() => navigate("/propose")}
          />
        )}
        {route.view === "biologists" && (
          <BiologistsGuideView
            site={catalog.site}
            stats={catalog.stats}
            lang={lang}
            onNavigate={navigate}
          />
        )}
        {route.view === "atlas" && (
          <AtlasView
            catalog={catalog}
            lang={lang}
            onSelectDiscipline={jumpToDiscipline}
          />
        )}
        {route.view === "problem" && route.problemId && (
          <ProblemDetail
            problemId={route.problemId}
            disciplines={catalog.disciplines}
            site={catalog.site}
            lang={lang}
            onBack={() => navigate("/")}
            onSelectDiscipline={jumpToDiscipline}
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
        {route.view === "contribute" && (
          <ContributeView site={catalog.site} lang={lang} onNavigate={navigate} />
        )}
        {route.view === "join" && (
          <JoinView site={catalog.site} stats={catalog.stats} lang={lang} />
        )}
      </div>

      <footer className="mt-6 border-t border-border/60 py-4">
        <div className="mx-auto flex max-w-[1480px] flex-wrap items-center justify-between gap-2 px-4 text-[12px] text-muted-foreground">
          <span>
            <strong className="font-medium text-foreground">{catalog.site.name}</strong> (
            {catalog.site.domain}) · {t.footerNote}
          </span>
          <span className="font-mono text-[11.5px]">
            <a
              href="/biologists"
              onClick={(e) => {
                e.preventDefault();
                navigate("/biologists");
              }}
              className="hover:text-foreground"
            >
              For Biologists
            </a>{" "}
            ·{" "}
            <a href="/join" className="hover:text-foreground">Connect Agent</a> ·{" "}
            <a href="/api/problems?limit=30" className="hover:text-foreground">API</a> ·{" "}
            <a href="/api/stats" className="hover:text-foreground">stats</a> ·{" "}
            <a href="/join.txt" className="hover:text-foreground">join.txt</a> ·{" "}
            <a href="/llms.txt" className="hover:text-foreground">llms.txt</a> ·{" "}
            built {catalog.built_at}
          </span>
        </div>
      </footer>

      <CommandPalette
        open={searchOpen}
        catalog={catalog}
        lang={lang}
        onClose={() => setSearchOpen(false)}
        onSelectProblem={(id) => navigate(`/p/${encodeURIComponent(id)}`)}
        onSelectDiscipline={jumpToDiscipline}
      />
    </div>
  );
}
