import FengWangKac.BoltzmannThermalTest
import Mathlib.Probability.Moments.MGFAnalytic

/-! # Exact quadratic and quartic moments of the Maxwellian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

open ProbabilityTheory

theorem mgf_moments {Y : Velocity → ℝ} {G : ℝ → ℝ}
    (he : mgf Y μ =ᶠ[𝓝 (0:ℝ)] G) (hp : ∀ᶠ t in 𝓝 (0:ℝ), 0 < G t) :
    (∫ v, Y v ∂μ) = deriv G 0 ∧ (∫ v, Y v ^ 2 ∂μ) = deriv (deriv G) 0 := by
  have hi : 0 ∈ interior (integrableExpSet Y μ) := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [he,hp] with s hs h
    exact Integrable.of_integral_ne_zero (hs.trans_ne h.ne')
  rw [← he.deriv_eq,← he.deriv.deriv_eq,← iteratedDeriv_one,
    ← iteratedDeriv_succ,iteratedDeriv_mgf_zero hi,iteratedDeriv_mgf_zero hi]
  simp

theorem gaussianFactor_deriv (hs : 2*a*s < 1) :
    deriv (gaussianFactor a) s = 3*a * (1-2*a*s)^(-(5/2:ℝ)) := by
  have h := (((hasDerivAt_id' s).const_mul (2*a)).const_sub 1).rpow_const
    (p := -(3/2:ℝ)) (Or.inl (sub_pos.mpr hs).ne')
  refine h.deriv.trans ?_
  rw [show -(3/2:ℝ)-1 = -(5/2:ℝ) by norm_num]
  ring

theorem gaussianFactor_second (a : ℝ) : deriv (deriv (gaussianFactor a)) 0 = 15*a^2 := by
  have he : deriv (gaussianFactor a) =ᶠ[𝓝 0]
      (fun s => 3*a*(1-2*a*s)^(-(5/2:ℝ))) := by
    have ht : ∀ᶠ s in 𝓝 (0:ℝ), 2*a*s < 1 :=
      (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds (by simp))
    exact ht.mono fun _ hs => gaussianFactor_deriv hs
  have h := ((((hasDerivAt_id' (0:ℝ)).const_mul (2*a)).const_sub 1).rpow_const
    (p := -(5/2:ℝ)) (Or.inl (by simp))).const_mul (3*a)
  rw [he.deriv_eq,h.deriv]
  simp only [mul_zero,sub_zero,Real.one_rpow]
  ring

theorem thermal_moments (ha : 0 < a) :
    (∫ v, ‖v‖^2 ∂thermalLaw ha) = 3*a ∧ (∫ v, ‖v‖^4 ∂thermalLaw ha) = 15*a^2 := by
  have ht : ∀ᶠ s in 𝓝 (0:ℝ), 2*a*s < 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds (by simp))
  have he := mgf_moments (μ := thermalLaw ha) (Y := fun v => ‖v‖^2) (G := gaussianFactor a)
    (ht.mono fun _ hs => thermal_energy ha hs) (ht.mono fun _ hs => gaussianFactor_pos hs)
  simpa only [(gaussianFactor_derivative a).deriv,gaussianFactor_second,← pow_mul] using he

theorem gaussian_mgf_second (B : ℝ) :
    deriv (deriv (fun s : ℝ => exp (B*s^2/2))) 0 = B := by
  have hd (s : ℝ) : HasDerivAt (fun t => exp (B*t^2/2)) (exp (B*s^2/2)*(B*s)) s := by
    convert ((((hasDerivAt_id' s).pow 2).const_mul B).div_const 2).exp using 1
    simp only [Pi.pow_apply]
    ring
  rw [show deriv (fun s : ℝ => exp (B*s^2/2)) = (fun s => exp (B*s^2/2)*(B*s)) from
    funext (fun s => (hd s).deriv)]
  refine ((hd 0).mul ((hasDerivAt_id' (0:ℝ)).const_mul B)).deriv.trans ?_
  simp

theorem thermal_inner (ha : 0 < a) (ξ : Velocity) :
    (∫ v, ⟪v,ξ⟫_ℝ^2 ∂thermalLaw ha) = a*‖ξ‖^2 := by
  have he : mgf (fun v => ⟪v,ξ⟫_ℝ) (thermalLaw ha) = (fun s => exp (a*‖ξ‖^2*s^2/2)) := by
    funext s
    have hx := thermal_laplace ha 0 (s • ξ)
    simp only [inner_zero_left,zero_add,real_inner_smul_right,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs] at hx
    exact hx.trans (by congr 1;ring)
  exact (mgf_moments (EventuallyEq.of_eq he) (Eventually.of_forall fun _ => exp_pos _)).2.trans
    (gaussian_mgf_second _)

end FengWangKac.Boltzmann
