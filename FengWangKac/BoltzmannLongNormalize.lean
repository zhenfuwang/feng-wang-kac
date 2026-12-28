import FengWangKac.BoltzmannLongScaling

/-! # Centering and setting temperature one with a scalar velocity dilation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem rescale_test (hr : 0 < r) (w : Velocity) (f ψ : Velocity → ℝ) :
    (∫ v, ψ v * rescale w r f v) = ∫ v, ψ (r⁻¹ • (v-w)) * f v := by
  rw [← rescale_integral hr w (fun v => ψ (r⁻¹ • (v-w)) * f v)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [rescale,affineVelocity,add_sub_cancel_left,inv_smul_smul₀ hr.ne']
  ring

theorem centered_momentum (hr : 0 < r) (hf : LogSlice f c C a A L) (z : Velocity) :
    (∫ v, ⟪v,z⟫_ℝ * rescale (bulk f) r f v) = 0 := by
  rw [rescale_test hr]
  simp_rw [real_inner_smul_left,inner_sub_left,mul_assoc,sub_mul]
  rw [integral_const_mul,integral_sub (momentum_int hf.density hf.bounds z)
    (hf.density.integrable.const_mul _),integral_const_mul,totals_project (totals hf) z,
    hf.density.mass]
  ring

theorem centered_energy (hr : 0 < r) (hf : LogSlice f c C a A L) (hh : r^2 = heat f) :
    (∫ v, ‖v‖^2 * rescale (bulk f) r f v) = 3 := by
  rw [rescale_test hr]
  have hi := energy_int hf.density hf.bounds
  have hj := (momentum_int hf.density hf.bounds (bulk f)).const_mul 2
  have hk := hf.density.integrable.const_mul (‖bulk f‖^2)
  simp_rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_sub_sq_real,mul_assoc,add_mul,sub_mul]
  simp only [mul_assoc]
  rw [integral_const_mul,integral_add (hi.sub' hj) hk,integral_sub hi hj,
    integral_const_mul,totals_project (totals hf) (bulk f),real_inner_self_eq_norm_sq,
    integral_const_mul,hf.density.mass]
  unfold heat kinetic at hh
  field_simp
  linarith

theorem normalized_moments (hr : 0 < r) (hf : LogSlice f c C a A L) (hh : r^2 = heat f) :
    SameMoments (rescale (bulk f) r f) (thermal 1 0) := by
  have ht := Packets.thermal_zero one_pos
  refine ⟨(rescale_density hr hf.density _).mass.trans ht.mass.symm,fun z => ?_,?_⟩
  · rw [centered_momentum hr hf,totals_project ht z,inner_zero_left]
  rw [centered_energy hr hf hh,ht.energy,mul_one]

end LongTime

end FengWangKac.Boltzmann
