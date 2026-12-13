# Paper and source

[Paper (PDF)](six-roots.pdf) · [Editable manuscript](manuscript.md) · [Formal proof](../proof/README.md)

Jeremy Lawrence wrote this paper with the assistance of OpenAI Codex. The manuscript explains the proof and identifies Lean lemmas for the longer combinatorial arguments and computations. Its source is UTF-8 text with Markdown headings, page separators, numbered displays and a diagram rendered by [render.py](render.py).

The PDF was prepared with Python, [ReportLab](https://www.reportlab.com/) 4.4.9 and [DejaVu](https://dejavu-fonts.github.io/) Serif, Serif Bold, Sans, Sans Bold and Sans Mono. With these available, run the following from the repository root, setting `SIX_FONT_DIR` to the directory containing the five TTF files if needed.

```sh
python3 -B paper/render.py ../six-roots-rebuilt.pdf
```

The renderer includes generation metadata, so new PDFs need not be byte-identical. It embeds font subsets under the [font terms](FONT-NOTICE.txt). The [proof build](../proof/README.md) does not use any typesetting software.
