import FengWangKac.BoltzmannHSLBelt

/-! # A transverse family of hard-sphere collisions -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


/-- The first output travels on the sphere over the original diameter. -/
theorem out_eq (q : Pair) (σ : Direction) :
    (outgoing q σ).1 = center q + (speed q / 2) • (σ : Velocity) := by
  simp only [outgoing,assemble]
  module

theorem center_le (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖center (x,y)‖ ≤ B := by
  simp only [center,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
  linarith [norm_add_le x y]

theorem out_le (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (σ : Direction) :
    ‖(outgoing (x,y) σ).1‖ ≤ 2*B := by
  rw [out_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,unit_norm,mul_one,Real.norm_of_nonneg (div_nonneg (speed_nonneg _) (by norm_num))]
  have hs : speed (x,y) ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  linarith [center_le hx hy]

theorem along_incoming (v z : Velocity) :
    ⟪(incoming (v,z) : Velocity),v-z⟫_ℝ = ‖v-z‖ := by
  change ⟪(incoming (v,z) : Velocity),relative (v,z)⟫_ℝ = speed (v,z)
  rw [← relative_eq, real_inner_smul_right,real_inner_self_eq_norm_sq,unit_norm,one_pow,mul_one]

theorem sphere_defect (p z v : Velocity) :
    ‖v-center (p,z)‖^2 - (speed (p,z)/2)^2 = ⟪v-z,v-p⟫_ℝ := by
  have he : v-center (p,z) = (2:ℝ)⁻¹ • ((v-z)+(v-p)) := by
    simp only [center]; module
  have hd : relative (p,z) = (v-z)-(v-p) := by simp only [relative]; module
  rw [speed,hd,he,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹),
    mul_pow,div_pow,norm_add_sq_real,norm_sub_sq_real (v-z) (v-p)]
  ring

/-- A narrow band in the first scattering variable controls the defect in
the Thales relation of the next collision. -/
theorem choose_belt (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hv : ‖v-center (x,y)‖ ≤ δ)
    (hd : 0 < δ) (hs : 8*δ ≤ speed (x,y)) (e : Direction) (r : ℝ) :
    ∃ c : ℝ, |c| ≤ 1/2 ∧ ∀ σ ∈ belt e c (r/(8*B)),
      |⟪(e : Velocity),v-(outgoing (x,y) σ).1⟫_ℝ| ≤ r / 8 := by
  let H := speed (x,y) / 2
  have hl : 4*δ ≤ H := by unfold H; linarith
  have hp : 0 < H := by linarith
  have hu : H ≤ B := by
    have hv : speed (x,y) ≤ ‖x‖+‖y‖ := norm_sub_le x y
    unfold H; linarith
  let A := ⟪(e : Velocity),v-center (x,y)⟫_ℝ
  have ha : |A| ≤ δ := (abs_real_inner_le_norm _ _).trans (by simpa using hv)
  refine ⟨A/H,?_,fun σ hσ => ?_⟩
  · rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith
  change |dot e σ - A/H| ≤ _ at hσ
  rw [out_eq,← sub_sub,inner_sub_right,real_inner_smul_right]
  change |A - H * dot e σ| ≤ r / 8
  have hB := hp.trans_le hu
  calc
    _ = |H*(dot e σ - A/H)| := by
      rw [mul_sub,mul_div_cancel₀ _ hp.ne',abs_sub_comm]
    _ = H * |dot e σ - A/H| := by rw [abs_mul,abs_of_pos hp]
    _ ≤ B * (r/(8*B)) := mul_le_mul hu hσ (abs_nonneg _) hB.le
    _ = _ := by field_simp

theorem close_to_sphere (hd : 0 < δ) (hi : r ≤ δ)
    (hz : 4*δ ≤ ‖v-z‖) (hp : |⟪(incoming (v,z) : Velocity),v-p⟫_ℝ| ≤ r / 8) :
    2*δ ≤ speed (p,z) ∧ |‖v-center (p,z)‖ - speed (p,z)/2| ≤ r/2 := by
  have ha : ⟪(incoming (v,z) : Velocity),p-z⟫_ℝ ≤ speed (p,z) := by
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [unit_norm,one_mul]; exact le_rfl
  have he := along_incoming v z
  rw [inner_sub_right] at he ha
  rw [inner_sub_right] at hp
  have hq : ‖v-z‖ ≤ 2*speed (p,z) := by linarith [(abs_le.mp hp).2]
  have hs : 2*δ ≤ speed (p,z) := by linarith
  have ha' : |‖v-center (p,z)‖^2 - (speed (p,z)/2)^2| ≤ r/2 * (speed (p,z)/2) := by
    rw [sphere_defect]
    change |⟪relative (v,z),v-p⟫_ℝ| ≤ _
    rw [← relative_eq,real_inner_smul_left,abs_mul,abs_of_nonneg (speed_nonneg _),
      inner_sub_right]
    have ht : speed (v,z) ≤ 2*speed (p,z) := hq
    exact (mul_le_mul ht hp (abs_nonneg _) (by linarith)).trans_eq (by ring)
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by linarith [norm_nonneg (v-center (p,z))] : 0 ≤ ‖v-center (p,z)‖ + speed (p,z)/2)] at ha'
  refine ⟨hs,le_of_mul_le_mul_right ?_ (by linarith : 0 < speed (p,z)/2)⟩
  rw [mul_comm] at ha'
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
    (abs_nonneg _)).trans ha'

theorem cap_reaches (hB : 0 < B) (hr : 0 < r) (hs : speed (p,z) ≤ 3*B)
    (hv : |‖v-center (p,z)‖ - speed (p,z)/2| ≤ r/2)
    (hσ : σ ∈ cap (incoming (v,center (p,z)) : Velocity) (r/(4*B))) :
    (outgoing (p,z) σ).1 ∈ closedBall v r := by
  let H := speed (p,z) / 2
  let c := center (p,z)
  let e := incoming (v,c)
  have hn : 0 ≤ H := div_nonneg (speed_nonneg _) (by norm_num)
  have hm : ‖v-c‖ • (e : Velocity) = v-c := relative_eq (v,c)
  have he : (outgoing (p,z) σ).1 - v =
      H • ((σ : Velocity) - e) + (H - ‖v-c‖) • (e : Velocity) := by
    rw [out_eq,smul_sub,sub_smul,hm]
    change c + H • (σ : Velocity) - v = _
    module
  rw [mem_closedBall,dist_eq_norm,he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hn,Real.norm_eq_abs,unit_norm,mul_one,
    abs_sub_comm]
  have hq : H ≤ 2*B := by unfold H; linarith
  refine (add_le_add (mul_le_mul hq hσ (norm_nonneg _) (by positivity)) hv).trans ?_
  field_simp
  linarith

end HSL
end FengWangKac.Boltzmann
