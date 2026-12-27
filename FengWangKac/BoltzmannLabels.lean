import FengWangKac.BoltzmannReversal
import Mathlib.Tactic.FinCases

/-! # Separating two specified particle labels from all remaining coordinates -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}

abbrev Others (i j : Fin n) := {k : Fin n // ¬ (k = i ∨ k = j)} → Velocity
abbrev Chosen (i j : Fin n) := {k : Fin n // k = i ∨ k = j}

def indices (h : i ≠ j) : Fin 2 ≃ Chosen i j where
  toFun a := if a = 0 then ⟨i,Or.inl rfl⟩ else ⟨j,Or.inr rfl⟩
  invFun b := if b.val = i then 0 else 1
  left_inv a := by fin_cases a <;> simp [h.symm]
  right_inv b := by
    apply Subtype.ext
    rcases b.property with he|he
    · simp [he]
    · simp [he,h.symm]

def extract (i j : Fin n) (V : Configuration n) : Pair := (V i,V j)

def separate (h : i ≠ j) : Configuration n ≃ᵐ Pair × Others i j :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => Velocity) (fun k => k = i ∨ k = j)).trans
    (MeasurableEquiv.prodCongr
      ((MeasurableEquiv.piCongrLeft (fun _ => Velocity) (indices h)).symm.trans
        MeasurableEquiv.finTwoArrow) (MeasurableEquiv.refl _))

theorem separate_preserving (h : i ≠ j) :
    MeasurePreserving (separate h) volume volume := by
  have ha := (volume_preserving_finTwoArrow Velocity).comp
    (volume_measurePreserving_piCongrLeft (fun _ => Velocity) (indices h)).symm
  exact (ha.prod (MeasurePreserving.id (volume : Measure (Others i j)))).comp
    (volume_preserving_piEquivPiSubtypeProd (fun _ => Velocity) (fun k => k = i ∨ k = j))

theorem separate_fst (h : i ≠ j) (V : Configuration n) : (separate h V).1 = extract i j V := by
  rfl

theorem separate_snd (h : i ≠ j) (V : Configuration n) : (separate h V).2 =
    fun k => V k.val := rfl

def replacePair (i j : Fin n) (V : Configuration n) (p : Pair) : Configuration n :=
  fun k => if k = i then p.1 else if k = j then p.2 else V k

@[simp] theorem replace_first (i j : Fin n) (V : Configuration n) (p : Pair) :
    replacePair i j V p i = p.1 := by simp [replacePair]

theorem replace_second (h : i ≠ j) (V : Configuration n) (p : Pair) :
    replacePair i j V p j = p.2 := by simp [replacePair,h.symm]

@[simp] theorem replace_extract (i j : Fin n) (V : Configuration n) :
    replacePair i j V (extract i j V) = V := by
  funext k
  unfold replacePair extract
  split_ifs <;> simp_all

theorem extract_replace (h : i ≠ j) (V : Configuration n) (p : Pair) :
    extract i j (replacePair i j V p) = p := by
  rw [extract,replace_first,replace_second h]

theorem separate_replace (h : i ≠ j) (V : Configuration n) (p : Pair) :
    separate h (replacePair i j V p) = (p,(separate h V).2) := by
  refine Prod.ext ((separate_fst h _).trans (extract_replace h _ _)) ?_
  funext k
  have hh := not_or.mp k.property
  simp [separate_snd,replacePair,hh.1,hh.2]

theorem continuous_replacePair (i j : Fin n) : Continuous (Function.uncurry (replacePair i j)) := by
  refine continuous_pi fun k => ?_
  simp only [Function.uncurry,replacePair]
  split_ifs <;> fun_prop

end FengWangKac.Boltzmann
