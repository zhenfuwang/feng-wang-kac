import FengWangKac.BoltzmannHSEbbLebesgue

/-! # Hölder estimates on compact velocity balls -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}

/-- A pointwise size bound and Hölder modulus on a centered closed ball. -/
def Controlled (g : Velocity → ℝ) (X M δ : ℝ) : Prop :=
  (∀ x, ‖x‖ ≤ X → g x ∈ Icc 0 M) ∧
    ∀ x, ‖x‖ ≤ X → ∀ y, ‖y‖ ≤ X → |g x-g y| ≤ M*‖x-y‖^δ

theorem Flat.bounded (ho : Flat f (X+2) C R δ) (hf : Density f)
    (hc : 0 ≤ C) (hδ : 0 < δ) (hr : r ∈ Ioc 0 R) (hu : r ≤ 1) (hx : ‖x‖ ≤ X) :
    value f x ∈ Icc 0 (sumCost C δ * r^δ + 1 / area r) := by
  have ht := ho.limit hf hc (hr.1.trans_le hr.2) hδ hx
  refine ⟨ge_of_tendsto ht ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mean_nn hf hs x
  linarith [(abs_le.mp (ho.approx hf hc hδ hr hu hx)).2,mean_le hf hr.1 x]

theorem Flat.control (ho : Flat f (X+2) C R δ) (hf : Density f)
    (hc : 0 ≤ C) (hδ : 0 < δ) (hR : 0 < R) :
    ∃ M ≥ (1:ℝ), Controlled (value f) X M δ := by
  let r := min R 1
  have hr : r ∈ Ioc 0 R := ⟨lt_min hR zero_lt_one,min_le_left _ _⟩
  have hu : r ≤ 1 := min_le_right _ _
  have hp := hr.1
  let S := sumCost C δ * r^δ + 1 / area r
  let M := max (max 1 S) (max (2*sumCost C δ+C) (S/r^δ))
  have hM : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h₀ : S ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have h₁ : 2*sumCost C δ+C ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : S/r^δ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hh {z : Velocity} (hz : ‖z‖ ≤ X) := ho.bounded hf hc hδ hr hu hz
  refine ⟨M,hM,(fun x hx => ⟨(hh hx).1,(hh hx).2.trans h₀⟩),?_⟩
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    rw [sub_self,abs_zero]
    positivity
  have hd := norm_sub_pos_iff.mpr hxy
  rcases le_total ‖x-y‖ r with he|he
  · exact (ho.modulus hf hc hδ ⟨hd,he.trans hr.2⟩ (he.trans hu) hx hy le_rfl).trans
      (mul_le_mul_of_nonneg_right h₁ (by positivity))
  have hx' := hh hx
  have hy' := hh hy
  have he' := ((div_le_iff₀ (by positivity : 0 < r^δ)).mp h₂).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le he hδ.le) (by linarith : 0 ≤ M))
  exact (abs_sub_le_iff.mpr ⟨(sub_le_self _ hy'.1).trans hx'.2,
    (sub_le_self _ hx'.1).trans hy'.2⟩).trans he'

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
