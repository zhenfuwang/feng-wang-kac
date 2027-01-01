import FengWangKac.BoltzmannTailRegularityIteration

/-! # Uniform collision estimates above the angular order on every late interval -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TailRegularity
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open Spatial Comparison EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {k : ℕ} {j κ c₀ : ℝ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Partial Partial.Smoothing

theorem late_exponent (hγ : VerySoft γ) (hv : 0 < ν₀) (hu : ν₀ < 1) :
    ∃ α ∈ Ioo ν₀ 1, ∀ {b : Angular} {β : ℝ → ℝ} {l D : ℝ}
      {f : Velocity → ℝ} {S : Scheme b γ f} {φ : ℕ → ℕ} {u : ℝ → Velocity → ℝ}
      {s t : ℝ}, S.Limit φ u → PowerAngles b β ν₀ (π/2) l D →
      BoundedFrom u s → s < t → RegularFrom u t α := by
  obtain ⟨Δ⟩ := Spatial.scales_closed hγ hu hv le_rfl
  refine ⟨ν₀+Δ.η,⟨lt_add_of_pos_right _ Δ.gain,Δ.fit⟩,?_⟩
  intro b β l D f S φ u s t hl hb hs ht
  obtain ⟨a,ha,ha'⟩ := exists_between ht
  obtain ⟨n,hn⟩ := exists_nat_ge (ν₀/Δ.η)
  have hh := iterate Δ hl hb hs n ha
  rw [min_eq_left (((div_le_iff₀ Δ.gain).mp hn).trans
    (le_add_of_nonneg_right Δ.gain.le))] at hh
  exact improve Δ hl hb (hh.available hl hb (hs.1.trans ha.le) ⟨hv,hu⟩)
    ⟨hv.le,le_rfl⟩ (hs.1.trans ha.le) ha'

theorem RegularFrom.profiles (hl : S.Limit φ u) (hs : 0 ≤ s) (hd : δ ∈ Ioo (0:ℝ) 1)
    (h : RegularFrom u s δ) :
    ∃ M ≥ (1:ℝ), ∀ a ≥ s, Spatial.Profile (field u a) M δ := by
  obtain ⟨K,hK⟩ := h
  refine ⟨budget f K,budget_one _ _,fun a ha => ?_⟩
  have ht := hs.trans ha
  exact make_profile hl ht ((hK _ ha).cont hd.1).measurable
    (value_ae (hl.density _ ht)) (hK _ ha) ⟨hd.1.le,hd.2⟩

theorem on_finite (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (hd : δ ∈ Ioo ν₀ 1) (h : RegularFrom u s δ) :
    ∃ K ≥ (1:ℝ), ∀ T, Spatial.Pointwise b γ ν₀ δ u (Ioo s T) K := by
  obtain ⟨M,hM,hp'⟩ := h.profiles hl hs ⟨hb.exponent.1.trans hd.1,hd.2⟩
  have hu := hd.1.trans hd.2
  let H := optimalFee γ ν₀ D M δ
  have hH := optimalFee_nn hb hd.1 hu (zero_lt_one.trans_le hM) γ
  let Q := moduleCost H (δ-ν₀) (fluxPrice b γ f) (Modulus.holderConstant b γ f D ν₀)
  let K := max M (max (Spatial.amount γ M*fractional b δ) Q)
  have h₁ : M ≤ K := le_max_left _ _
  have h₂ : Spatial.amount γ M*fractional b δ ≤ K :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : Q ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hM.trans h₁,fun T => ?_⟩
  have hp (a) (ha : a ∈ Icc s T) := hp' a ha.1
  have hv (a) (ha : a ∈ Ioo s T) := hp a (Ioo_subset_Icc_self ha)
  have hq (a) (ha : a ∈ Ioo s T) (x : Velocity) :
      |source b γ u a x| ≤ K :=
    (collision_size (hv _ ha) S.soft hb hd.1 x).trans h₂
  have hd' (a) (ha : a ∈ Ioo s T) := field_deriv hl hb hs hd.1 hp ha
  refine ⟨fun a ha => ⟨(hv _ ha).toDensity,
    value_ae (hl.density _ (hs.trans ha.1.le))⟩,fun a ha x =>
      ⟨((hv _ ha).upper x).trans h₁,hq a ha x⟩,fun a ha x =>
      ⟨(physical (hv a ha) S.soft hb hd.1 x).1,hd' a ha x⟩,?_⟩
  intro a ha c hc x y
  constructor
  · have h₄ := (convex_Ioo s T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => field u z y) (f' := fun z => source b γ u z y)
      (fun z hz => (hd' z hz y).hasDerivWithinAt)
      (fun z hz => (Real.norm_eq_abs _).trans_le (hq z hz y)) hc ha
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at h₄
    rw [mul_add]
    exact (abs_sub_le _ (field u a y) _).trans (add_le_add (((hv a ha).change _ _).trans
      (mul_le_mul_of_nonneg_right h₁ (by positivity))) h₄)
  rw [← source_eq hl hb (hs.trans ha.1.le) (hv _ ha) hd.1,
    ← source_eq hl hb (hs.trans hc.1.le) (hv _ hc) hd.1]
  have ho (t) (ht : t ∈ Ioo s T) := flux_flat hl hb (hs.trans ht.1.le)
    (hv t ht) hd.1 (max ‖x‖ ‖y‖+2)
  exact (Flow.flux_holder hl hb hu hs hH (sub_pos.mpr hd.1) ho ha hc
    (le_max_left _ _) (le_max_right _ _)).trans (mul_le_mul_of_nonneg_right h₃
      ((Real.rpow_nonneg (norm_nonneg _) _).trans (le_max_left _ _)))

end TailRegularity
end FengWangKac.Boltzmann.Continuation.Viscosity
