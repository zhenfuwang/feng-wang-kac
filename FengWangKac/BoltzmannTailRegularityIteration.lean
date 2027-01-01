import FengWangKac.BoltzmannTailRegularitySlab

/-! # Iterating the velocity estimate with constants independent of the final time -/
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

variable (Δ : Spatial.Scales γ ν₀ α)

theorem oscillation (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : 0 < c) (hd : δ ≤ α)
    (hu : ∀ T, Slab u s T c M δ) (hs : 0 ≤ s) (ht : s < t) :
    ∃ R > (0:ℝ), ∀ a ≥ t, ∀ X, Oscillation (u a) X 1 R (δ+Δ.η) := by
  have hh := (Δ.ready hb hd hc M).and
    ((Δ.outside hl δ).and (Δ.waited (Spatial.force_pos hc hb.lower_pos _) (sub_pos.mpr ht) δ))
  obtain ⟨R,hR,hr⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  refine ⟨R,hR,fun a ha X r h₁ x _ y _ hx => ?_⟩
  obtain ⟨h₂,h₃,h₄⟩ := hr h₁
  have hst := ht.le.trans ha
  have h₅ : Slab u s a c M δ := hu a
  have hw := h₄ (a-s) (sub_le_sub ha le_rfl)
  rw [one_mul,← add_assoc]
  exact h₂.gain hl hc hb h₅ hs hst (fun z hz => h₃ z (hs.trans hz.1)) hw hx

theorem improve (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : AvailableFrom u s δ) (hd : δ ∈ Icc (0:ℝ) α) (hs : 0 ≤ s) (ht : s < t) :
    RegularFrom u t (δ+Δ.η) := by
  obtain ⟨c,hc,M,h₁⟩ := hu
  obtain ⟨R,hR,h₂⟩ := oscillation Δ hl hb hc hd.2 h₁ hs ht
  have hδ := add_pos_of_nonneg_of_pos hd.1 Δ.gain
  have h₃ : 0 ≤ 1/unitArea := div_nonneg zero_le_one unitArea_pos.le
  refine ⟨Spatial.envelope (1/unitArea) R (δ+Δ.η),fun a ha => ?_⟩
  have hf := hl.density a (hs.trans (ht.le.trans ha))
  have hv (X : ℝ) := uniform_control (X := X) ((h₂ a ha (X+2)).flat zero_le_one) hf h₃ hδ hR
  exact ⟨fun x => (hv ‖x‖).1 x le_rfl,
    fun x y => (hv (max ‖x‖ ‖y‖)).2 x (le_max_left _ _) y (le_max_right _ _)⟩

theorem iterate (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : BoundedFrom u s) (n : ℕ) (ht : s < t) :
    RegularFrom u t (min α (n*Δ.η+Δ.η)) := by
  induction n generalizing t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_add]
    have h := improve Δ hl hb (begin_slab hl hb hs) ⟨le_rfl,Δ.target.1.le⟩ hs.1 ht
    rw [zero_add] at h
    exact h.lower ⟨le_min Δ.target.1.le Δ.gain.le,min_le_right _ _⟩
  | succ n ih =>
    obtain ⟨a,ha,ha'⟩ := exists_between ht
    have he := Δ.gain
    have hh : 0 < min α (n*Δ.η+Δ.η) := lt_min Δ.target.1 (by positivity)
    have hv : α < 1 := Δ.target.2.trans_lt (Δ.order.1.trans_le Δ.order.2)
    have hk := (ih ha).available hl hb (hs.1.trans ha.le)
      ⟨hh,(min_le_left _ _).trans_lt hv⟩
    refine (improve Δ hl hb hk ⟨hh.le,min_le_left _ _⟩ (hs.1.trans ha.le) ha').lower
      ⟨le_min Δ.target.1.le (by positivity),?_⟩
    rcases le_total α (n*Δ.η+Δ.η) with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right he.le)
    rw [min_eq_right h,Nat.cast_succ,add_mul,one_mul]
    exact min_le_right _ _

end TailRegularity
end FengWangKac.Boltzmann.Continuation.Viscosity
