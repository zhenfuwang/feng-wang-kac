import FengWangKac.BoltzmannWindowMassRemote

/-! # Removing remote centers and proving necessity at regular times -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace WindowMass
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}

open LocalMass

def InteriorTest (u : ℝ → Velocity → ℝ) (T κ ν₀ j δ H : ℝ) :=
  ∃ z > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ Ioo (T-H*r^ν₀) T, ∀ x : Velocity,
    bracket x < r^(-z) →
    (bracket x ^ j)^3 * (∫ y in closedBall x r, u t y) ≤ δ * r^κ

theorem Test.interior (hs : Test u T κ ν₀ j δ H) : InteriorTest u T κ ν₀ j δ H := by
  obtain ⟨d,hd,h⟩ := hs
  refine ⟨1,one_pos,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hd] with r hr
  exact fun t ht x _ => h r hr t ht x

theorem InteriorTest.test (hs : InteriorTest u T κ ν₀ j δ H)
    (hl : S.Limit φ u) (ht : 0 < T) (hn : 0 < ν₀) (hj : 0 < j) (hδ : 0 < δ) :
    Test u T κ ν₀ j δ H := by
  obtain ⟨z,hz,h⟩ := hs
  obtain ⟨d,hd,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((h.and (remote hl hj hz hδ κ)).and (small_cost hn ht H))
  refine ⟨d,hd,fun r hr t ht x => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hh hr
  rcases lt_or_ge (bracket x) (r^(-z)) with hv|hv
  · exact h₁ _ ht _ hv
  exact h₂ _ ((sub_nonneg.mpr h₃).trans ht.1.le) _ hv

theorem height (hf : Density f) (hh : ∀ᵐ y ∂volume, f y ≤ M) (hr : 0 < r) (x : Velocity) :
    (∫ y in closedBall x r, f y) ≤ (π*4/3*M)*r^3 := by
  refine (integral_mono_ae hf.integrable.integrableOn
    (integrableOn_const measure_closedBall_lt_top.ne) (ae_restrict_of_ae hh)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,volume_velocity_ball x hr.le]
  ring

theorem from_regular (hl : S.Limit φ u) (ht : 0 < T)
    (h : LocallyBounded u T) (hn : 0 < ν₀) (hj : 0 < j) (hk : κ < 3)
    (hδ : 0 < δ) (H : ℝ) : InteriorTest u T κ ν₀ j δ H := by
  obtain ⟨d,hd,M,hM,hm⟩ := h
  let z := (3-κ)/(6*j)
  have hz : 0 < z := div_pos (sub_pos.mpr hk) (by positivity)
  have he : 0 < 3-z*j*3-κ := by
    have hi : z*(6*j) = 3-κ := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨z,hz,?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos,small_cost hn (lt_min hd ht) H,
    small_cost he hδ (π*4/3*M)] with r hr hp hε
  intro t hy x hx
  have ht' : 0 ≤ t := (sub_nonneg.mpr (hp.trans (min_le_right _ _))).trans hy.1.le
  have hf := hl.density _ ht'
  have hm' := hm t (by
    rw [mem_ball,Real.dist_eq,abs_lt]
    have hh := hp.trans (min_le_left _ _)
    constructor <;> linarith only [hy.1,hy.2,hd,hh])
  have hd' := height hf hm' hr.1 x
  have hv := bracket_pos x
  have h₁ := hr.1
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow hv.le hx.le hj.le) 3) hd' (integral_nonneg hf.nonneg)
    (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hε (Real.rpow_nonneg h₁.le κ))
  rw [← Real.rpow_mul h₁.le,← Real.rpow_mul_natCast h₁.le,← Real.rpow_natCast r 3,
    mul_left_comm,← Real.rpow_add h₁,mul_assoc (π*4/3*M),← Real.rpow_add h₁]
  congr 2
  push_cast
  ring

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
