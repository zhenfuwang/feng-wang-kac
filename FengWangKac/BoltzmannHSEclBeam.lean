import FengWangKac.BoltzmannHSEclRadius

/-! # Averaging the reserved cap over a full velocity ball -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Frozen

variable {F₀ : Velocity → ℝ} {U : Frame}
def channels (b : Angular) (s : ℝ) (F₀ : Velocity → ℝ) (x w : Velocity) (σ : Direction) :=
  ribbon b (incoming (x,w)) s σ * F₀ (shift (x,w) σ)

def beam (b : Angular) (s X : ℝ) (F₀ : Velocity → ℝ) (x w : Velocity) :=
  cutoff X ‖x-w‖ * (∫ σ, channels b s F₀ x w σ ∂surface)

theorem channels_meas (hm : Measurable F₀) (b : Angular) (s : ℝ) (x : Velocity) :
    Measurable (Function.uncurry (channels b s F₀ x)) := by
  have hi := measurable_incoming.comp
    (show Measurable (fun p : Velocity × Direction => (x,p.1)) from
      measurable_const.prodMk measurable_fst)
  have hs := continuous_speed.measurable.comp
    (show Measurable (fun p : Velocity × Direction => (x,p.1)) from
      measurable_const.prodMk measurable_fst)
  have h₁ : Measurable (fun p : Velocity × Direction => shift (x,p.1) p.2) :=
    (hs.div_const 2).smul ((measurable_subtype_coe.comp measurable_snd).sub
      (measurable_subtype_coe.comp hi))
  have ha : Measurable (fun p : Velocity × Direction => dot (incoming (x,p.1)) p.2) := by
    have hh := measurable_cosine.comp
      (show Measurable (fun p : Velocity × Direction => ((x,p.1),p.2)) from
        (measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    simp only [Function.comp_def,Function.uncurry,cosine] at hh
    exact hh
  have hb : Measurable (fun p : Velocity × Direction => ribbon b (incoming (x,p.1)) s p.2) :=
    Measurable.ite ((measurable_arccos.comp ha) measurableSet_Ioc)
      (b.measurable.comp ha) measurable_const
  exact hb.mul (hm.comp h₁)

theorem beam_meas (hm : Measurable F₀) (b : Angular) (s X : ℝ) (x : Velocity) :
    Measurable (beam b s X F₀ x) :=
  ((cutoff_meas X).comp (measurable_const.sub measurable_id).norm).mul
    (channels_meas hm b s x).stronglyMeasurable.integral_prod_right'.measurable

theorem beam_nn (hh : ∀ z, 0 ≤ F₀ z) (b : Angular) (s X : ℝ) (x w : Velocity) :
    0 ≤ beam b s X F₀ x w :=
  mul_nonneg (cutoff_nn _ _) (integral_nonneg fun _ =>
    mul_nonneg (ribbon_nn _ _ _ _) (hh _))

theorem channels_price (hb : Charges b ν₀ G) (hs : 0 < s)
    (hm : Measurable F₀) (hh : ∀ z, F₀ z ∈ Icc 0 1) (x w : Velocity) :
    Expected surface (channels b s F₀ x w) (G*s^(-ν₀)) := by
  have h : Measurable (channels b s F₀ x w) :=
    (ribbon_meas _ _ _).mul (hm.comp (Continuous.measurable (by unfold shift; fun_prop)))
  exact (ribbon_bound hb (incoming (x,w)) hs).mono h
    (fun _ => mul_nonneg (ribbon_nn _ _ _ _) (hh _).1)
    (fun _ => mul_le_of_le_one_right (ribbon_nn _ _ _ _) (hh _).2)

theorem beam_int (hb : Charges b ν₀ G) (hs : 0 < s)
    (hm : Measurable F₀) (hh : ∀ z, F₀ z ∈ Icc 0 1) (X : ℝ) (x : Velocity) :
    Integrable (beam b s X F₀ x) := by
  have hi := ((cutoff_int X).mul_const (G*s^(-ν₀))).comp_sub_left x
  refine hi.mono' (beam_meas hm b s X x).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (beam_nn (fun _ => (hh _).1) _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (channels_price hb hs hm hh x w).le (cutoff_nn _ _)

theorem beam_rotated (b : Angular) (s X : ℝ) (F₀ : Velocity → ℝ)
    (x : Velocity) (U : Frame) (hd : 0 < d) :
    beam b s X F₀ x (x-frameMap U (d • (pole:Velocity))) =
      cutoff X d * ∫ σ, ribbon b pole s σ * F₀ (frameMap U (d • arm σ)) ∂surface := by
  rw [beam,sub_sub_cancel,LinearIsometryEquiv.norm_map,norm_smul,unit_norm,mul_one,
    Real.norm_of_nonneg hd.le]
  apply congrArg (cutoff X d * ·)
  rw [← (turn_preserving (frameMap U)).integral_comp' (channels b s F₀ x
    (x-frameMap U (d • (pole:Velocity))))]
  apply integral_congr_ae
  filter_upwards with σ
  have he : ribbon b (rotate U pole) s (rotate U σ) = ribbon b pole s σ := by
    have hh : dot (rotate U pole) (rotate U σ) = dot pole σ := dot_turn (frameMap U) rfl σ
    simp only [ribbon,bend,hh]
  change channels b s F₀ x _ (rotate U σ) = _
  rw [channels,rotated_axis x U hd,he,rotated_jump x U σ hd]

theorem beam_mean (hb : Charges b ν₀ G) (hs : 0 < s)
    (hm : Measurable F₀) (hh : ∀ z, F₀ z ∈ Icc 0 1) (X : ℝ) (x : Velocity) :
    (∫ w, beam b s X F₀ x w) =
      ∫ σ, ribbon b pole s σ * disk X F₀ ‖arm σ‖ ∂surface := by
  let Q := fun z => beam b s X F₀ x (x-z)
  have hQ : Measurable Q := (beam_meas hm b s X x).comp (measurable_const.sub measurable_id)
  have hI : Integrable Q := (integrable_comp_sub_left _ x).mpr (beam_int hb hs hm hh X x)
  have h₁ (z) : |F₀ z| ≤ 1 := (abs_of_nonneg (hh z).1).trans_le (hh z).2
  refine (integral_sub_left_eq_self (beam b s X F₀ x) volume x).symm.trans
    ((radial_frame hQ hI).symm.trans (Eq.trans ?_ (orbit_disk hb hs hm h₁ _)))
  apply integral_congr_ae
  have h₀ : ∀ᵐ z : Velocity ∂volume, z ≠ 0 := by simp [ae_iff]
  filter_upwards [h₀] with z hz
  have hu : ‖z‖ = ‖‖z‖ • (pole:Velocity)‖ := by simp [norm_smul]
  rw [frame_fst hu Q,← orbit_radial hb hs hm h₁ z,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun U => beam_rotated b s X F₀ x U (norm_pos_iff.mpr hz))

end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
