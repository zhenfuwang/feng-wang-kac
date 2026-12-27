import FengWangKac.BoltzmannEnvelope
import FengWangKac.FluxEnvelope

/-! # Product Gaussian envelopes in unweighted L² -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}

def bell (C a : ℝ) (v : Velocity) := C * exp (-a * ‖v‖ ^ 2)

def profile (C a : ℝ) (V : Configuration n) := tensorDensity (bell C a) V

theorem profile_nonneg (hC : 0 ≤ C) (a : ℝ) (V : Configuration n) : 0 ≤ profile C a V :=
  tensorDensity_nonneg (fun _ => mul_nonneg hC (exp_pos _).le) V

theorem profile_eq (C a : ℝ) (V : Configuration n) :
    profile C a V = C^n * exp (-a * (momentumEnergy V).2) := by
  simp only [profile,bell,tensorDensity,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,momentumEnergy,Finset.mul_sum,exp_sum]

theorem profile_integrable (C : ℝ) (ha : 0 < a) :
    Integrable (profile (n := n) C a) :=
  tensorDensity_integrable ((gaussian_integrable_velocity ha).const_mul C)

theorem profile_L2 (C : ℝ) (ha : 0 < a) :
    MemLp (profile (n := n) C a) 2 := by
  refine (memLp_two_iff_integrable_sq (profile_integrable C ha).1).mpr ?_
  apply (profile_integrable (n := n) (C^2) (show 0 < 2*a by positivity)).congr
  filter_upwards with V
  rw [profile_eq,profile_eq,mul_pow,← pow_mul,← pow_mul,mul_comm n,
    ← Real.exp_nat_mul, Nat.cast_ofNat]
  congr 2
  ring

def upper (n : ℕ) (C : ℝ) (ha : 0 < a) : State n :=
  (profile_L2 C ha).toLp (profile C a)

theorem upper_ae (n : ℕ) (C : ℝ) (ha : 0 < a) :
    ⇑(upper n C ha) =ᵐ[volume] profile C a :=
  (profile_L2 C ha).coeFn_toLp

theorem upper_envelope (n : ℕ) (C : ℝ) (ha : 0 < a) : Envelope (upper n C ha) := by
  refine ⟨(profile_integrable C ha).congr (upper_ae n C ha).symm,
    fun p => C^n * exp (-a * p.2),?_⟩
  exact (upper_ae n C ha).trans (ae_of_all _ fun V => profile_eq C a V)

end FengWangKac.Boltzmann
