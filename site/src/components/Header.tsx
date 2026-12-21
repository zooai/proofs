'use client'

import { Moon, Sun } from 'lucide-react'
import { useTheme } from 'next-themes'
import type { SiteConfig } from '@/config/proofs'

interface HeaderProps {
  config: SiteConfig
}

const NAV_LINKS = [
  { label: 'Papers', href: 'https://papers.zoo.ngo' },
  { label: 'ZIPs', href: 'https://zips.zoo.ngo' },
  { label: 'Hanzo Proofs', href: 'https://proofs.hanzo.ai' },
  { label: 'Lux Proofs', href: 'https://proofs.lux.network' },
  { label: 'GitHub', href: 'https://github.com/zooai/proofs' },
]

export function Header({ config }: HeaderProps) {
  const { theme, setTheme } = useTheme()

  return (
    <header className="border-b border-border bg-background/90 backdrop-blur-sm sticky top-0 z-50">
      <div className="max-w-7xl mx-auto px-6 py-4">
        <div className="flex items-center justify-between gap-4">
          <a href="/" className="flex items-center gap-3 group">
            <Logo />
            <div>
              <span className="block text-base font-semibold tracking-tight text-foreground">
                {config.name}
              </span>
              <span className="block text-xs font-mono text-muted-foreground">
                proofs.zoo.ngo
              </span>
            </div>
          </a>

          <div className="flex items-center gap-4">
            <nav className="hidden lg:flex items-center gap-5 text-sm">
              {NAV_LINKS.map((link) => (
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
            </nav>
            <button
              type="button"
              onClick={() => setTheme(theme === 'dark' ? 'light' : 'dark')}
              className="p-2 rounded-md border border-border text-muted-foreground hover:text-foreground hover:bg-accent transition-colors"
              aria-label="Toggle monochrome theme"
            >
              <Sun className="h-4 w-4 hidden dark:block" />
              <Moon className="h-4 w-4 block dark:hidden" />
            </button>
          </div>
        </div>
      </div>
    </header>
  )
}

function Logo() {
  return (
    <svg
      viewBox="0 0 100 100"
      className="w-7 h-7 text-foreground shrink-0"
      xmlns="http://www.w3.org/2000/svg"
      aria-hidden="true"
    >
      <circle
        cx="50"
        cy="50"
        r="36"
        fill="none"
        stroke="currentColor"
        strokeWidth="6"
      />
      <circle cx="38" cy="42" r="5" fill="currentColor" />
      <circle cx="62" cy="42" r="5" fill="currentColor" />
      <path
        d="M36 60 Q50 72 64 60"
        fill="none"
        stroke="currentColor"
        strokeWidth="4.5"
        strokeLinecap="round"
      />
    </svg>
  )
}
