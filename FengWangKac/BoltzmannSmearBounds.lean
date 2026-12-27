import FengWangKac.BoltzmannSmearLower
import FengWangKac.BoltzmannMaxwellParameters

/-! # Two Gaussian envelopes at the exact subgaussian variance and particle initialization -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P Q : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}

variable [IsProbabilityMeasure μ]

theorem LaplaceBound.smear_tilt (h : LaplaceBound μ τ) (ha : 0 < a) (v ξ : Velocity) :
    exp ⟪v,ξ⟫_ℝ * smear a μ v ≤ thermalScale a * exp ((a+τ)*‖ξ‖^2/2) := by
  let K := thermalScale a * exp (a*‖ξ‖^2/2)
  have hk : 0 < K := mul_pos (thermalScale_pos ha) (exp_pos _)
  rw [smear,← integral_const_mul]
  refine (integral_mono ((thermal_input_integrable ha v).const_mul _)
    ((h ξ).integrable.const_mul K) ?_).trans ?_
  · intro w
    change exp ⟪v,ξ⟫_ℝ * thermal a w v ≤ K * exp ⟪w,ξ⟫_ℝ
    rw [thermal_tilt ha,exp_add]
    have hu : thermal a (w+a • ξ) v ≤ thermalScale a := by
      simpa only [Real.norm_eq_abs] using (le_abs_self _).trans (thermal_bound ha (w+a • ξ) v)
    exact (mul_le_mul_of_nonneg_left hu (mul_pos (exp_pos _) (exp_pos _)).le).trans_eq
      (by unfold K; ring)
  rw [integral_const_mul,add_mul,add_div,exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (h ξ).le hk.le

theorem LaplaceBound.smear_upper (h : LaplaceBound μ τ) (ha : 0 < a) (ht : 0 ≤ τ)
    (v : Velocity) : smear a μ v ≤ bell (thermalScale a) (1/(2*(a+τ))) v := by
  have hb : 0 < a+τ := by positivity
  let ξ := (a+τ)⁻¹ • v
  refine le_of_mul_le_mul_left ((h.smear_tilt ha v ξ).trans_eq ?_) (exp_pos _)
  rw [bell,mul_left_comm (exp _),← exp_add]
  congr 2
  unfold ξ
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hb).le]
  field_simp
  ring

theorem LaplaceBound.smear_bounds (h : LaplaceBound μ τ) (ha : 0 < a) (ht : 0 ≤ τ) :
    TwoGaussians (smear a μ) (smearFloor a τ) (thermalScale a) (1/(2*(a+τ))) (1/(2*a)) :=
  ⟨smearFloor_pos ha _,thermalScale_pos ha,by positivity,by positivity,
    h.smear_lower ha,h.smear_upper ha ht⟩

theorem LaplaceBound.datum (h : LaplaceBound μ τ) (ha : 0 < a) (ht : 0 ≤ τ) :
    GaussianDatum (smear a μ) (thermalScale a) (1/(2*(a+τ))) :=
  ⟨thermalScale_pos ha,by positivity,(smear_density ha μ).integrable,(smear_density ha μ).mass,
    ae_of_all _ fun v => ⟨((smear_density ha μ).pos v).le,h.smear_upper ha ht v⟩⟩

theorem LaplaceBound.smear (h : LaplaceBound μ τ) (ha : 0 < a) :
    LaplaceBound ((smear_density ha μ).law : Measure Velocity) (a+τ) := by
  rw [smear_law]
  exact h.smooth ha

theorem LaplaceBound.particle_moments (h : LaplaceBound μ τ) (ha : 0 < a) (ht : 0 ≤ τ)
    (hn : 2 ≤ n) (hb : b.Folded) (hs : 0 ≤ s) :
    let hf := h.datum ha ht
    SubsetMoments (hf.solution hn hb (le_refl 0) s) (a+τ) ∧
    ∀ ε ∈ Ioc 0 (π/2), SubsetMoments (hf.truncated hn hb (le_refl 0) ε s) (a+τ) :=
  maxwell_particle_moments (h.datum ha ht) (smear_density ha μ)
    (h.smear_bounds ha ht) (h.smear ha) hn hb hs

end FengWangKac.Boltzmann
