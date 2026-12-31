import FengWangKac.BoltzmannCappedLossPropagation

/-! # Global classical continuation and chaos from logarithmic control at one density cutoff -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CappedLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

theorem test_of_majorant (hl : S.Limit φ u) (hs : 0 ≤ s) (hr : 0 < r)
    (h : IntegralLoss.Majorant u γ s T Z) : Test b γ u s T r := by
  let a := 2*b.betaTwo*(∫ y in Ioc s T, Z y)
  let M := r*exp (a+1)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,hM,Z,⟨h.integrable,h.nonneg,?_⟩,?_⟩
  · filter_upwards [h.bound,ae_restrict_mem measurableSet_Ioc] with y hy hy'
    have hf := hl.density y (hs.trans hy'.1.le)
    have hm := hf.measurable
    intro x
    exact (hy x).mono (by fun_prop) (fun v => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (le_min (hf.nonneg v) hM.le)) fun v => mul_le_mul_of_nonneg_left
        (min_le_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [show M/r = exp (a+1) by unfold M; field_simp,Real.log_exp]
  exact lt_add_one _

theorem initial (hl : S.Limit φ u) (hf : Datum f C a L) : ∀ᵐ v ∂volume, u 0 v ≤ C := by
  rw [hl.initial]
  exact ae_of_all _ hf.slice.bounds.upper_const

theorem global_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ ≤ -2) :
    (∀ T > 0, Test b γ u 0 T C) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  constructor
  · intro h
    apply (CapMass.slice_iff hl hf hb hg hd rfl (by linarith : 2 ≤ -(γ+ν₀))).mp
    intro T ht
    obtain ⟨M,_,hm⟩ := (h T ht).propagate hl le_rfl ht.le hf.amplitude (initial hl hf)
    exact ⟨M,hm T (right_mem_Icc.mpr ht.le)⟩
  intro h T ht
  obtain ⟨Z,hZ⟩ := (IntegralLoss.compact_iff hl hf hb hg hd hc).mpr h T ht
  exact test_of_majorant hl le_rfl hf.amplitude hZ

theorem chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ ≤ -2)
    (h : ∀ T > 0, Test b γ u 0 T C) :
    UniformChaos (particles hf.slice hb.folded S.soft) u :=
  IntegralLoss.chaos hl hf hb hg hd hc
    ((IntegralLoss.global_iff hl hf hb hg hd hc).mpr ((global_iff hl hf hb hg hd hc).mp h))

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
