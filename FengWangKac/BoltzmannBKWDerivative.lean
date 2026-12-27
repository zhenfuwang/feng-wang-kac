import FengWangKac.BoltzmannBKWOperator
import FengWangKac.BoltzmannThermalDerivatives

/-! # Differentiating the explicit Maxwell solution and identifying its collision operator -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann.BKW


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
variable {x₁ y₁ : ℝ}

theorem thermal_derivative (h : 0 < T) (v : Velocity) :
    HasDerivAt (fun s => thermal s 0 v)
      (thermal T 0 v * (‖v‖^2/(2*T^2)-3/(2*T))) T := by
  have hh := (ShortHeat.kernel_time (half_pos h) v).comp T ((hasDerivAt_id' T).div_const 2)
  have he : (fun s => thermal s 0 v) =ᶠ[𝓝 T] (fun s => ShortHeat.kernel (s/2) v) := by
    filter_upwards [lt_mem_nhds h] with s hs
    rw [thermal_kernel hs]
  apply (he.hasDerivAt_iff).mpr
  convert hh using 1
  rw [thermal_kernel h,ShortHeat.rate,ShortHeat.score_sq]
  field_simp
  ring

theorem constant_derivative (h : 0 < T) :
    HasDerivAt constantTerm (3/(2*T^2)) T := by
  have he := (((hasDerivAt_id' T).const_mul 5).sub_const 3).div
    ((hasDerivAt_id' T).const_mul 2) (by positivity)
  convert he using 1
  field_simp
  ring

theorem linear_derivative (h : 0 < T) :
    HasDerivAt linearTerm ((T-2)/(2*T^3)) T := by
  have he := ((hasDerivAt_id' T).const_sub 1).div
    (((hasDerivAt_id' T).pow 2).const_mul 2) (by simp only [Pi.pow_apply]; positivity)
  convert he using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem factor_derivative (h : 0 < T) (x : ℝ) :
    HasDerivAt (fun s => factor s x) (3/(2*T^2)+(T-2)/(2*T^3)*x) T :=
  (constant_derivative h).add ((linear_derivative h).mul_const x)

theorem differential (h : Admissible r) (hb : b.Cutoff) (ht : 0 ≤ t) (v : Velocity) :
    HasDerivAt (fun s => curve r b s v) (Q (full b 0) (curve r b t) (curve r b t) v) t := by
  have hp := (h.evolves b ht).pos
  have he := ((thermal_derivative hp v).mul
    (factor_derivative hp (‖v‖^2))).comp t (temp_derivative r b t)
  unfold curve
  rw [operator (h.evolves b ht) hb]
  convert he using 1
  unfold factor linearTerm constantTerm quartic
  field_simp
  ring

end FengWangKac.Boltzmann.BKW
