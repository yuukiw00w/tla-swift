import Foundation
import Testing

/// Slice 36: the website sources under website/ must not drift from
/// the repository they describe. Example code is embedded by
/// placeholder ({{example:Name.swift}}) so the pages always show the
/// shipped Examples/ files; conformance numbers quoted on the site
/// must appear in Conformance/README.md; internal links must resolve
/// to a page source. The generator (website/build_site.py) enforces
/// the same rules at build time — these tests pin them in swift test
/// so a broken page fails before CI's site job runs.
private var packageRoot: URL {
    URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
}

private func read(_ relative: String) throws -> String {
    try String(
        contentsOf: packageRoot.appendingPathComponent(relative),
        encoding: .utf8
    )
}

private func sitePages() throws -> [String: String] {
    let directory = packageRoot.appendingPathComponent("website/content")
    let names = try FileManager.default.contentsOfDirectory(atPath: directory.path)
    var pages: [String: String] = [:]
    for name in names where name.hasSuffix(".md") {
        pages[name] = try read("website/content/\(name)")
    }
    return pages
}

@Test func websiteHasTheCorePages() throws {
    let pages = try sitePages()
    for expected in [
        "index.md", "quickstart.md", "frontends.md", "tags.md",
        "cli.md", "conformance.md", "design.md",
    ] {
        #expect(pages[expected] != nil, "missing website/content/\(expected)")
    }
}

@Test func websiteExamplePlaceholdersResolve() throws {
    let pages = try sitePages()
    var placeholders = 0
    for (name, text) in pages {
        for match in text.matches(of: /\{\{example:([A-Za-z0-9._-]+)\}\}/) {
            placeholders += 1
            let example = String(match.1)
            let path = packageRoot
                .appendingPathComponent("Examples/\(example)").path
            #expect(
                FileManager.default.fileExists(atPath: path),
                "\(name) embeds missing Examples/\(example)"
            )
        }
    }
    // The quickstart and the three frontends embed real examples.
    #expect(placeholders >= 4)
}

@Test func websiteConformanceNumbersMatchTheRecord() throws {
    let record = try read("Conformance/README.md")
    let page = try #require(try sitePages()["conformance.md"])
    for number in ["893/900", "99.2%", "3244", "3280", "98.9%",
                   "282,251", "128,889", "44,044"] {
        #expect(record.contains(number), "Conformance/README.md lost \(number)")
        #expect(page.contains(number), "conformance page does not quote \(number)")
    }
}

@Test func websiteInternalLinksResolve() throws {
    let pages = try sitePages()
    for (name, text) in pages {
        for match in text.matches(of: /\]\(([a-z0-9-]+\.html)(#[a-z0-9-]+)?\)/) {
            let target = String(match.1)
            let source = target.replacingOccurrences(of: ".html", with: ".md")
            #expect(
                pages[source] != nil,
                "\(name) links to \(target) but website/content/\(source) is missing"
            )
        }
    }
}

@Test func websiteGeneratorAndWorkflowsExist() throws {
    for relative in [
        "website/build_site.py",
        ".github/workflows/pages.yml",
    ] {
        let path = packageRoot.appendingPathComponent(relative).path
        #expect(FileManager.default.fileExists(atPath: path), "missing \(relative)")
    }
    let ci = try read(".github/workflows/ci.yml")
    #expect(ci.contains("build_site.py"), "CI does not build the site")
}
