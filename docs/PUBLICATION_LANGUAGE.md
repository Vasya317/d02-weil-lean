# Public companion language

English is required on every public surface of this Lean companion. Use English in the README, coverage map, verification and application guides, source comments, examples, diagrams, figure captions and alternative text, GitHub metadata, release notes, attachment names and contents, and announcements about the companion. This applies to staged material, generated files, and links to reader documents.

The GitHub workflow rejects literal and escaped Cyrillic in tracked sources. The release builder also checks the source archive, release title, release notes, and announcement text. Publication requires a full English-language review in addition to the automated check. The automated rule checks for Cyrillic, while the review checks the language of the entire public surface.

Preserve mathematical notation, Lean identifiers, DOI links, and exact citation metadata. Keep pinned dependencies and exact copies of journal or repository records byte-identical.

Run the source check from the companion repository.

```sh
python -B tools/check_public_english.py
```
