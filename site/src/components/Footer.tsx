import type { SiteConfig } from '@/config/proofs'

interface FooterProps {
  config: SiteConfig
}

const ECOSYSTEM_LINKS = [
  { label: 'papers.zoo.ngo', href: 'https://papers.zoo.ngo' },
  { label: 'zips.zoo.ngo', href: 'https://zips.zoo.ngo' },
  { label: 'proofs.hanzo.ai', href: 'https://proofs.hanzo.ai' },
  { label: 'proofs.lux.network', href: 'https://proofs.lux.network' },
  { label: 'zoo.ngo', href: 'https://zoo.ngo' },
]

export function Footer({ config }: FooterProps) {
  const { stats, leanVersion } = config.dataset

  return (
    <footer className="border-t border-border mt-20">
      <div className="max-w-7xl mx-auto px-6 py-10">
        <div className="flex flex-col lg:flex-row items-start lg:items-center justify-between gap-6">
          <div className="space-y-1">
            <p className="text-sm font-medium text-foreground">
              &copy; {new Date().getFullYear()} {config.fullName}
            </p>
            <p className="text-xs font-mono text-muted-foreground">
              Lean {leanVersion} · {stats.totalModules} modules · {stats.totalTheorems} theorems · {stats.sorryCount} sorry · {stats.admitCount} admit · {stats.axiomCount} custom axioms
            </p>
          </div>

          <div className="flex flex-wrap items-center gap-x-5 gap-y-2 text-xs font-mono">
            <a
              href="/proofs.json"
              className="text-muted-foreground hover:text-foreground transition-colors"
            >
              proofs.json
            </a>
            <a
              href="/llms.txt"
              className="text-muted-foreground hover:text-foreground transition-colors"
            >
              llms.txt
            </a>
            {ECOSYSTEM_LINKS.map((link) => (
              <a
                key={link.href}
                href={link.href}
                target="_blank"
                rel="noopener noreferrer"
                className="text-muted-foreground hover:text-foreground transition-colors"
              >
                {link.label}
              </a>
            ))}
            <a
              href={config.repoUrl}
              target="_blank"
              rel="noopener noreferrer"
              className="text-muted-foreground hover:text-foreground transition-colors"
            >
              github.com/zooai/proofs
            </a>
          </div>
        </div>
      </div>
    </footer>
  )
}
