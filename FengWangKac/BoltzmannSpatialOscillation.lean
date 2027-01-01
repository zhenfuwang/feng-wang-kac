import FengWangKac.BoltzmannSpatialSchedule

/-! # Space-uniform cone estimates on every shorter time strip -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}

namespace Scales
variable (Δ : Scales γ ν₀ α)

theorem oscillation (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : 0 < c) (hd : δ ≤ α)
    (hu : Slab u s T c M δ) (hs : 0 ≤ s) (ht : s < t) :
    ∃ R > (0:ℝ), ∀ a ∈ Icc t T, ∀ X, Oscillation (u a) X 1 R (δ+Δ.η) := by
  have hh := (Δ.ready hb hd hc M).and
    ((Δ.outside hl δ).and (Δ.waited (force_pos hc hb.lower_pos _) (sub_pos.mpr ht) δ))
  obtain ⟨R,hR,hr⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  refine ⟨R,hR,fun a ha X r h₁ x _ y _ hx => ?_⟩
  obtain ⟨h₂,h₃,h₄⟩ := hr h₁
  have hst := ht.le.trans ha.1
  have h₅ : Slab u s a c M δ := fun _ h => hu _ ⟨h.1,h.2.trans ha.2⟩
  have hw := h₄ (a-s) (sub_le_sub ha.1 le_rfl)
  rw [one_mul,← add_assoc]
  exact h₂.gain hl hc hb h₅ hs hst (fun z hz => h₃ z (hs.trans hz.1)) hw hx

end Scales

/-- The constant in the mean-to-point estimate is independent of the center,
the size of the observation ball, and the density. -/
def envelope (C R δ : ℝ) :=
  let r := min R 1
  let S := sumCost C δ * r^δ + 1 / area r
  max (max 1 S) (max (2*sumCost C δ+C) (S/r^δ))

theorem uniform_control (ho : Flat f (X+2) C R δ) (hf : Density f)
    (hc : 0 ≤ C) (hδ : 0 < δ) (hR : 0 < R) :
    LocalMass.Controlled (LocalMass.value f) X (envelope C R δ) δ := by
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
  refine ⟨(fun x hx => ⟨(hh hx).1,(hh hx).2.trans h₀⟩),?_⟩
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

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
