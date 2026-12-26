import FengWangKac.SharpGhostSignInt
import FengWangKac.SharpGhostSample

/-!
# Conditional independent-copy comparison at fixed primary samples
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : β → Fin n → α → E} {W : Fin n → α → ℝ}
  {R : β → (Fin n → α) → ℝ}

def averagedLeft (ν : Measure β) (U : β → Fin n → α → E)
    (R : β → (Fin n → α) → ℝ) (a : ℝ) (z : (Fin n → α) × (Fin n → α)) :=
  ∫ t, left (U t) (R t) a z ∂ν

def averagedRight (ν : Measure β) (W : Fin n → α → ℝ)
    (R : β → (Fin n → α) → ℝ) (r : ℕ) (z : (Fin n → α) × (Fin n → α)) :=
  ((∫ t, R t z.1 ∂ν) + 1 + symCost r) * (scaleSum W z.1 + scaleSum W z.2)

omit [MeasurableSpace α] in
theorem swap_bound [IsProbabilityMeasure ν] {X Y : Fin n → α}
    (hX : Sample ν U W r X) (hY : Sample ν U W r Y)
    (hR : ∀ s, ∀ᵐ t ∂ν, 0 ≤ R t (mix s X Y))
    (hi : ∀ s, Integrable (fun t => R t (mix s X Y)) ν)
    (hm : ∀ s, AEMeasurable (fun t =>
      ‖value (U t) (mix s X Y) - value (U t) (mix s Y X)‖^2) ν)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    Integrable (fun t => left (U t) (R t) a (X,Y)) ν ∧
    (∑ s, averagedLeft ν U R a (exchange s (X,Y))) ≤
      ∑ s, averagedRight ν W R r (exchange s (X,Y)) := by
  let P (s : Mask n) (t : β) := R t (mix s X Y)
  let g (s : Mask n) (t : β) :=
    ‖value (U t) (mix s X Y) - value (U t) (mix s Y X)‖^2
  have hg (s) : 0 ≤ᵐ[ν] g s := ae_of_all _ (fun _ => sq_nonneg _)
  have hp (s) : 0 ≤ᵐ[ν] P s := hR s
  have hv := (hX.cost hr).add (hY.cost hr) hr
  have hs := ae_of_all ν (fun t => signed_difference U X Y t r)
  have hl := sign_integrable hp hi hg hm hv ha hr har hs
  have hh := average_signs hp hi hg hl hv (symCost_pos r).le ha hr har hs
  constructor
  · have h₁ : mix ∅ X Y = X := by funext i; simp [mix]
    have h₂ : mix ∅ Y X = Y := by funext i; simp [mix]
    simpa only [left,P,g,h₁,h₂] using hl ∅
  · simp only [averagedRight,exchange,scale_identity]
    exact hh

end FengWangKac.Sharp.Ghost
