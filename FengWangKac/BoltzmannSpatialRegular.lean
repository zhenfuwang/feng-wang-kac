import FengWangKac.BoltzmannSpatialRepresentatives

/-! # Uniform Hölder profiles for the canonical representative -/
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

theorem Bound.lower (h : Bound g M δ) (he : α ∈ Icc (0:ℝ) δ) : Bound g M α := by
  have hm := (h.1 0).1.trans (h.1 0).2
  refine ⟨h.1,fun x y => ?_⟩
  by_cases hx : x = y
  · subst y
    rw [sub_self,abs_zero]
    positivity
  rcases le_total ‖x-y‖ 1 with hu|hu
  · exact (h.2 x y).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (norm_sub_pos_iff.mpr hx) hu he.2) hm)
  exact (abs_sub_le_iff.mpr ⟨(sub_le_self _ (h.1 y).1).trans (h.1 x).2,
    (sub_le_self _ (h.1 x).1).trans (h.1 y).2⟩).trans
      (le_mul_of_one_le_right hm (Real.one_le_rpow hu he.1))

theorem Bound.cont (h : Bound g M δ) (hd : 0 < δ) : Continuous g := by
  have hh : LocalHolder g δ := fun _ _ => ⟨max 1 M,le_max_left _ _,
    fun x _ => ⟨(h.1 x).1,(h.1 x).2.trans (le_max_right _ _)⟩,
    fun x _ y _ => (h.2 x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  exact hh.continuous hd

def Regular (u : ℝ → Velocity → ℝ) (s t δ : ℝ) : Prop :=
  ∃ M, ∀ a ∈ Icc s t, Bound (LocalMass.value (u a)) M δ

theorem continuous_floor (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ c > (0:ℝ), ∀ t ≥ 0, ∀ g : Velocity → ℝ, Continuous g → g =ᵐ[volume] u t →
      ∀ w, ‖w‖ ≤ 10 → c ≤ g w := by
  obtain ⟨c,A,h⟩ := CompactChaos.uniform_floor S φ hb
  have hc := (h 0 le_rfl).amplitude
  have ha := (h 0 le_rfl).exponent
  refine ⟨c*exp (-A*10^2),by positivity,fun t ht g hG hg w hw => ?_⟩
  have he : (fun v => max (bell c A v) (g v)) =ᵐ[volume] g := by
    filter_upwards [Partial.Smoothing.version_eq hl ht,hg] with v hv hv'
    exact max_eq_right (((h t ht).lower v).trans_eq (hv.trans hv'.symm))
  have hh : Continuous (bell c A) := by unfold bell; fun_prop
  have hk : bell c A w ≤ g w :=
    max_eq_right_iff.mp (congrFun (Measure.eq_of_ae_eq he (hh.max hG) hG) w)
  refine le_trans ?_ hk
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (norm_nonneg w) hw 2) (neg_nonpos.mpr ha.le))) hc.le

theorem Regular.available (h : Regular u s T δ) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (hd : δ ∈ Ioo (0:ℝ) 1) : Available u s T δ := by
  obtain ⟨M,hm⟩ := h
  obtain ⟨c,hc,hh⟩ := continuous_floor hl hb
  refine ⟨c,hc,budget f M,fun t ht => ?_⟩
  have hu := hs.trans ht.1
  have hg := value_ae (hl.density t hu)
  have he := (hm t ht).cont hd.1
  exact ⟨_,hg.symm,make_profile hl hu he.measurable hg (hm t ht) ⟨hd.1.le,hd.2⟩,
    hh t hu _ he hg⟩

theorem Regular.lower (h : Regular u s T δ) (he : α ∈ Icc (0:ℝ) δ) : Regular u s T α := by
  obtain ⟨M,hm⟩ := h
  exact ⟨M,fun t ht => (hm t ht).lower he⟩

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
