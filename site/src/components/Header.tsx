import type { Lang, SiteConfig } from "../types";
import { UI_TEXT } from "../i18n";

export type RouteView = "catalog" | "problem" | "protocol" | "contribute" | "propose";

interface HeaderProps {
  site: SiteConfig;
  lang: Lang;
  view: RouteView;
  onLangChange: (lang: Lang) => void;
  onNavigate: (path: string) => void;
}

export function Header({ site, lang, view, onLangChange, onNavigate }: HeaderProps) {
  const t = UI_TEXT[lang];
  return (
    <header className="site-header">
      <div className="container header-inner">
        <button className="brand" onClick={() => onNavigate("/")} aria-label={site.name}>
          <img src="/favicon.svg" alt="" width={28} height={28} />
          <span>{site.name}</span>
          <span className="brand-domain">{site.domain}</span>
        </button>

        <nav className="nav-links" aria-label="Main navigation">
          <button
            className={`nav-btn ${view === "catalog" || view === "problem" ? "active" : ""}`}
            onClick={() => onNavigate("/")}
          >
            {t.navCatalog}
          </button>
          <button
            className={`nav-btn ${view === "protocol" ? "active" : ""}`}
            onClick={() => onNavigate("/protocol")}
          >
            {t.navProtocol}
          </button>
          <button
            className={`nav-btn ${view === "propose" ? "active" : ""}`}
            onClick={() => onNavigate("/propose")}
          >
            {lang === "ko" ? "난제 제안" : "Propose"}
          </button>
          <button
            className={`nav-btn ${view === "contribute" ? "active" : ""}`}
            onClick={() => onNavigate("/contribute")}
          >
            {t.navContribute}
          </button>
          <a className="nav-btn" href="/join.txt" target="_blank" rel="noreferrer">
            {t.navApi}
          </a>
        </nav>

        <div className="lang-toggle" role="group" aria-label="Language toggle">
          <button className={lang === "en" ? "active" : ""} onClick={() => onLangChange("en")}>
            EN
          </button>
          <button className={lang === "ko" ? "active" : ""} onClick={() => onLangChange("ko")}>
            KO
          </button>
        </div>
      </div>
    </header>
  );
}
