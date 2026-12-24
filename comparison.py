"""Cross-check the catalogue, its imported notation, and Star Fleet Math's inputs."""
import re

RESTORE = [("∃ c > (1 : ℝ)", "∃ c > (0 : ℝ)"),
           ("∀ k ≥ 1,", "∀ k ≥ 2,"),
           ("2 ^ d * (7680", "3 ^ d * (7680")]


def words(s):
    return " ".join(s.split())


def header(text, name):
    hits = re.findall(r"^theorem " + re.escape(name) + r"(?=\s)(.*?)(?= := by)", text, re.S | re.M)
    if len(hits) != 1:
        raise ValueError(f"{name} must occur once")
    return words(hits[0])


def definition(text, name):
    hits = re.findall(r"^(?:noncomputable )?def " + re.escape(name) + r"\b.*?(?=\n\n)",
                      text, re.S | re.M)
    if len(hits) != 1:
        raise ValueError(f"{name} must occur once")
    return words(hits[0])


def compare(folder, catalogue, adapter):
    fc = catalogue["394.lean"]
    notation = 'notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)'
    if catalogue["Basic.lean"].splitlines().count(notation) != 1 or \
            adapter.splitlines().count("local " + notation) != 1:
        raise ValueError("Check the natural argument of the catalogue notation")
    if definition(fc, "t") != definition(adapter, "t"):
        raise ValueError("The catalogue's minimum has changed")
    for part in ["i", "ii"]:
        name = "erdos_394.parts." + part
        if header(fc, name) != header(adapter, name):
            raise ValueError(f"Catalogue mismatch for {name}")
    root = folder / "Research"
    defs = (root / "Defs.lean").read_text()
    expected = {
        "consecutiveProduct": "def consecutiveProduct (k m : ℕ) : ℕ := ∏ i ∈ range k, (m + i)",
        "t": "noncomputable def t (k n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ n ∣ consecutiveProduct k m}",
        "Tsum": "noncomputable def Tsum (k : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, (t k n : ℝ)",
        "FirstQuestion": "def FirstQuestion : Prop := ∃ c : ℝ, c > 0 ∧ "
                         "(fun x : ℝ ↦ Tsum 2 x) =O[atTop] (fun x : ℝ ↦ x ^ 2 / (Real.log x) ^ c)",
        "SecondQuestion": "def SecondQuestion : Prop := ∀ k : ℕ, k ≥ 2 → "
                          "(fun x : ℝ ↦ Tsum (k + 1) x) =o[atTop] (fun x : ℝ ↦ Tsum k x)"
    }
    for name, body in expected.items():
        if definition(defs, name) != body:
            raise ValueError(f"Input mismatch for {name}")
    for file, name, prop in [
            ("FirstQuestion", "erdos394_first_question_proved", "FirstQuestion"),
            ("DenseHierarchyLittleO", "erdos394_second_target_proved", "SecondQuestion")]:
        if header((root / (file + ".lean")).read_text(), name) != ": " + prop:
            raise ValueError(f"Input mismatch for {name}")
    for part, before, after in [("i", "∃ c >", "∀ c >"), ("i", "t 2 n", "t 3 n"),
                                ("ii", "k ≥ 2", "k ≥ 3"), ("ii", "=o[", "=O[")]:
        name = "erdos_394.parts." + part
        if header(adapter.replace(before, after), name) == header(fc, name):
            raise ValueError(f"Undetected change to {before}")
    print("Matched the natural-cutoff notation, both goals, six definitions and four mutations.")
