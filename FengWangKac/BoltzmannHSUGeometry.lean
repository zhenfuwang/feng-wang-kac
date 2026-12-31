import FengWangKac.BoltzmannHSUDistortion

/-! # Changing the partner on a non-grazing angular sector -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

/-- Partner after scattering. -/
def partner (v w : Velocity) (σ : Direction) : Velocity := (outgoing (v,w) σ).2

theorem partner_id (v w : Velocity) (σ : Direction) :
    (2:ℝ) • partner v w σ = v + w - speed (v,w) • (σ : Velocity) := by
  simp only [partner,outgoing,assemble,center]
  module

theorem partner_gap (v w : Velocity) (σ : Direction) :
    (2:ℝ) • (v - partner v w σ) = relative (v,w) + speed (v,w) • (σ : Velocity) := by
  rw [smul_sub,partner_id,relative]
  dsimp
  module

theorem cos_id (p : Pair) (σ : Direction) :
    speed p * cosine p σ = ⟪relative p,(σ : Velocity)⟫_ℝ := by
  rw [cosine,← real_inner_smul_left,relative_eq]

theorem inner_le (x y : Velocity) : ⟪x,y⟫_ℝ ≤ ‖x‖ * ‖y‖ :=
  (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem partner_speed_aux (v x y : Velocity) (σ : Direction) :
    (speed (v,x) - speed (v,y)) * (1 + cosine (v,x) σ) ≤
      2 * dist (partner v x σ) (partner v y σ) := by
  have h : (2:ℝ) • (partner v y σ - partner v x σ) =
      relative (v,x) - relative (v,y) + (speed (v,x) - speed (v,y)) • (σ : Velocity) := by
    rw [smul_sub,partner_id,partner_id]
    simp only [relative]
    module
  have he := inner_le (relative (v,x)) ((2:ℝ) • (partner v y σ - partner v x σ))
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← dist_eq_norm,
    dist_comm, h,inner_add_right,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_smul_right,← cos_id] at he
  by_cases hx : speed (v,x) = 0
  · rw [hx,zero_sub]
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (speed_nonneg _))
      (by linarith only [(abs_le.mp (abs_cosine (v,x) σ)).1])).trans (by positivity)
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (speed_nonneg _) (Ne.symm hx))
  unfold speed at he ⊢
  linarith only [he,inner_le (relative (v,x)) (relative (v,y))]

theorem partner_speed (hδ : 0 < δ) (v x y : Velocity) (σ : Direction)
    (hx : δ ≤ 1 + cosine (v,x) σ) :
    speed (v,x) - speed (v,y) ≤ 2/δ * dist (partner v x σ) (partner v y σ) := by
  rcases le_total (speed (v,x)) (speed (v,y)) with h|h
  · exact (sub_nonpos.mpr h).trans (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
  exact (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h)).trans (partner_speed_aux _ _ _ _)

theorem partner_inverse (hδ : 0 < δ) (v x y : Velocity) (σ : Direction)
    (hx : δ ≤ 1 + cosine (v,x) σ) (hy : δ ≤ 1 + cosine (v,y) σ) :
    dist x y ≤ (2 + 2/δ) * dist (partner v x σ) (partner v y σ) := by
  have h : x - y = (2:ℝ) • (partner v x σ - partner v y σ) +
      (speed (v,x) - speed (v,y)) • (σ : Velocity) := by
    rw [smul_sub,partner_id,partner_id]
    module
  have hr : |speed (v,x) - speed (v,y)| ≤ 2/δ * dist (partner v x σ) (partner v y σ) := by
    refine abs_sub_le_iff.mpr ⟨partner_speed hδ _ _ _ _ hx,?_⟩
    rw [dist_comm]
    exact partner_speed hδ _ _ _ _ hy
  rw [dist_eq_norm,h,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← dist_eq_norm,
    norm_smul,unit_norm,mul_one,Real.norm_eq_abs]
  exact add_le_add le_rfl hr

theorem gap_norm (v w : Velocity) (σ : Direction) : ‖v - partner v w σ‖ ≤ speed (v,w) := by
  have h : ‖(2:ℝ) • (v - partner v w σ)‖ ≤ ‖relative (v,w)‖ + ‖speed (v,w) • (σ : Velocity)‖ :=
    (congrArg norm (partner_gap v w σ)).trans_le (norm_add_le _ _)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    norm_smul,unit_norm,Real.norm_of_nonneg (speed_nonneg _)] at h
  unfold speed at h ⊢
  linarith only [h]

theorem gap_cos (v w : Velocity) (σ : Direction) :
    2 * ⟪v - partner v w σ,(σ : Velocity)⟫_ℝ = speed (v,w) * (1 + cosine (v,w) σ) := by
  rw [← real_inner_smul_left,partner_gap,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,unit_norm,mul_add,cos_id]
  ring

theorem gap_speed (hδ : 0 < δ) (v w : Velocity) (σ : Direction)
    (hc : δ ≤ 1 + cosine (v,w) σ) :
    speed (v,w) ≤ 2/δ * (1 + ‖v‖) * (1 + ‖partner v w σ‖) := by
  have hi := inner_le (v - partner v w σ) (σ : Velocity)
  rw [unit_norm,mul_one] at hi
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hδ]
  linarith only [mul_le_mul_of_nonneg_left hc (speed_nonneg (v,w)),gap_cos v w σ,hi,
    norm_sub_le v (partner v w σ),mul_nonneg (norm_nonneg v) (norm_nonneg (partner v w σ))]

theorem gap_cap (hδ : δ ≤ 1) (v w : Velocity) (σ : Direction)
    (hr : 0 < speed (v,w)) (hc : 1 - δ ≤ cosine (v,w) σ) :
    1 - δ ≤ dot (north (v - partner v w σ)) σ := by
  have hi : ‖v - partner v w σ‖ * dot (north (v - partner v w σ)) σ =
      ⟪v - partner v w σ,(σ : Velocity)⟫_ℝ := by
    rw [dot,← real_inner_smul_left,north_eq]
  have hh : 0 < ‖v - partner v w σ‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg _)
    rw [hz,zero_mul] at hi
    have hp := mul_pos hr (show 0 < 1 + cosine (v,w) σ by linarith)
    linarith only [hi,gap_cos v w σ,hp]
  apply le_of_mul_le_mul_left _ hh
  rw [hi]
  linarith only [gap_cos v w σ,
    mul_le_mul_of_nonneg_right (gap_norm v w σ) (sub_nonneg.mpr hδ),
    mul_le_mul_of_nonneg_left hc hr.le,mul_nonneg hr.le
      (show 0 ≤ δ by linarith only [hc,(abs_le.mp (abs_cosine (v,w) σ)).2])]


def angle (v : Velocity) : Encounter → ℝ :=
  Function.uncurry cosine ∘ (fun p => ((v,p.1),p.2))

def sector (v : Velocity) (δ : ℝ) := (fun p => 1 + angle v p) ⁻¹' Ici δ

def push (v : Velocity) (p : Encounter) : Encounter := (partner v p.1 p.2,p.2)

def spread (v : Velocity) (δ : ℝ) (h : Encounter → ℝ) :=
  (sector v δ).indicator (h ∘ push v)



theorem angle_meas (v : Velocity) : Measurable (angle v) := by
  have hv : Measurable (fun p : Encounter => ((v,p.1),p.2)) :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact measurable_cosine.comp hv

theorem sector_meas (v : Velocity) (δ : ℝ) : MeasurableSet (sector v δ) := by
  have hi : Measurable (fun p => (1:ℝ) + angle v p) := measurable_const.add (angle_meas v)
  exact hi (measurableSet_Ici (a := δ))
theorem partner_meas (v : Velocity) :
    Measurable (fun p : Encounter => partner v p.1 p.2) := by
  have hv : Measurable (fun p : Encounter => ((v,p.1),p.2)) :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact (continuous_outgoing.measurable.comp hv).snd

theorem Cost.spread {h : Encounter → ℝ} (hh : Cost h B) (v : Velocity) (hδ : 0 < δ) :
    Cost (HSU.spread v δ h) ((2 + 2/δ)^3 * B) := by
  have hu := sector_meas v δ
  have hp := partner_meas v
  have hd := distortion_map (by positivity : 0 ≤ 2 + 2/δ) hp hu fun σ x hx y hy =>
      partner_inverse hδ v x y σ hx hy
  exact hh.distort hu (hp.prodMk measurable_snd) (by positivity : 0 ≤ (2 + 2/δ)^3) hd

end FengWangKac.Boltzmann.HSU
