import FengWangKac.BoltzmannHSLmFatou

/-! # Convergence of unbounded observables by two applications of Fatou's lemma -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {Q P : E → ℝ}
variable {V W H : ℕ → E → ℝ} {F : E → ℝ}

/-- The observations are controlled by a multiple of the mass
density plus an arbitrarily small multiple of a common budget. -/
structure Transfer (μ : Measure E) (V W H : ℕ → E → ℝ) (Q P F : E → ℝ) (M K : ℝ) : Prop where
  base : ∀ n, Integrable (V n) μ
  mass : ∀ n, (∫ x, V n x ∂μ) = M
  bound : ∀ n, Expected μ (W n) K
  positive : ∀ n x, 0 ≤ W n x
  tested : ∀ n, Integrable (H n) μ
  estimate : ∀ ε > (0:ℝ), ∃ A : ℝ, ∀ n x, |H n x| ≤ A * V n x + ε * W n x
  tends : ∀ᵐ x ∂μ, Tendsto (fun n => V n x) atTop (𝓝 (Q x)) ∧
    Tendsto (fun n => W n x) atTop (𝓝 (P x)) ∧
    Tendsto (fun n => H n x) atTop (𝓝 (F x))
  end_base : Integrable Q μ
  end_mass : (∫ x, Q x ∂μ) = M

namespace Transfer

variable (h : Transfer μ V W H Q P F M K)
include h

theorem budget : Expected μ P K :=
  expected_limit h.bound h.positive (h.tends.mono fun _ hx => hx.2.1)

theorem integrable : Integrable F μ := by
  obtain ⟨A,hA⟩ := h.estimate 1 one_pos
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (h.tested n).aestronglyMeasurable) (h.tends.mono fun _ hx => hx.2.2)
  refine ((h.end_base.const_mul A).add'' (h.budget.integrable.const_mul 1)).mono' hm ?_
  filter_upwards [h.tends] with x hx
  rw [Real.norm_eq_abs]
  exact le_of_tendsto_of_tendsto' hx.2.2.abs
    ((hx.1.const_mul _).add (hx.2.1.const_mul _)) (fun n => hA n x)

theorem lower {a : ℝ} (ha : a < ∫ x, F x ∂μ) :
    ∀ᶠ n in atTop, a < ∫ x, H n x ∂μ := by
  by_contra hbad
  have hbad' : ∃ᶠ n in atTop, (∫ x, H n x ∂μ) ≤ a := by
    simpa only [not_eventually,not_lt] using hbad
  have hK := (integral_nonneg (h.positive 0)).trans (h.bound 0).le
  let ε := ((∫ x, F x ∂μ) - a) / (K + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr ha) (by positivity)
  have hlo : ε*K < (∫ x, F x ∂μ) - a := by
    have he : ε*(K+1) = (∫ x, F x ∂μ) - a := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hε]
  obtain ⟨A,hA⟩ := h.estimate ε hε
  let R := fun n x => A * V n x + ε * W n x + H n x
  have hi (n) : Integrable (R n) μ :=
    (((h.base n).const_mul _).add'' ((h.bound n).integrable.const_mul _)).add'' (h.tested n)
  have hn (n) : ∀ᵐ x ∂μ, 0 ≤ R n x :=
    ae_of_all _ fun x => by unfold R; linarith only [neg_le_abs (H n x),hA n x]
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (𝓝 (A*Q x + ε*P x + F x)) :=
    h.tends.mono fun _ hx => ((hx.1.const_mul _).add (hx.2.1.const_mul _)).add hx.2.2
  have hk : ∃ᶠ n in atTop, (∫ x, R n x ∂μ) ≤ A*M + ε*K + a := by
    refine hbad'.mono ?_
    intro n hn
    rw [show (∫ x, R n x ∂μ) = A*M + ε * (∫ x, W n x ∂μ) + (∫ x, H n x ∂μ) by
      unfold R
      rw [integral_add (((h.base n).const_mul _).add'' ((h.bound n).integrable.const_mul _))
        (h.tested n),integral_add ((h.base n).const_mul _) ((h.bound n).integrable.const_mul _),
        integral_const_mul,integral_const_mul,h.mass]]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.bound n).le hε.le)) hn
  have he := (expected_frequently hi hn hl hk).le
  rw [integral_add ((h.end_base.const_mul _).add'' (h.budget.integrable.const_mul _)) h.integrable,
    integral_add (h.end_base.const_mul _) (h.budget.integrable.const_mul _),
    integral_const_mul,integral_const_mul,h.end_mass] at he
  have hp : 0 ≤ ∫ x, P x ∂μ := integral_nonneg_of_ae
    (h.tends.mono fun x hx => ge_of_tendsto' hx.2.1 (fun n => h.positive n x))
  linarith only [he,hlo,mul_nonneg hε.le hp]


theorem neg : Transfer μ V W (fun n x => -H n x) Q P (fun x => -F x) M K := by
  refine ⟨h.base,h.mass,h.bound,h.positive,fun n => (h.tested n).neg,?_,
    h.tends.mono (fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.neg⟩),h.end_base,h.end_mass⟩
  intro ε hε
  obtain ⟨A,hA⟩ := h.estimate ε hε
  exact ⟨A,fun n x => by rw [abs_neg]; exact hA n x⟩

theorem integral_limit :
    Tendsto (fun n => ∫ x, H n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) := by
  refine tendsto_order.mpr ⟨fun _ ha => h.lower ha,?_⟩
  intro a ha
  have hn : -a < ∫ x, -F x ∂μ := by rw [integral_neg]; exact neg_lt_neg ha
  simpa only [integral_neg,neg_lt_neg_iff] using h.neg.lower hn

end Transfer

end Continuation.Viscosity
end FengWangKac.Boltzmann
