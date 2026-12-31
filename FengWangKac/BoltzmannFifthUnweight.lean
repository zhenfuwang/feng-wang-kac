import FengWangKac.BoltzmannFifthPower

/-! # From a weighted average to a superquadratic particle moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Late
open JointEntropyPair Sharp Sums InformationTheory LongTime Relaxation

variable {n k m : ℕ} {i j : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {p : Pair} {σ : Direction} {V : Configuration n} {F G : Configuration n → ℝ}
variable {x y z h X Y S I : ℝ} {Z : ∀ n, ℝ → State n}
variable {μ : Measure Velocity} {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ}
variable {ξ η : Velocity} {ρ κ : ℝ} {ι : Type*}
open ParticleFI ParticleFI.Marginal
variable {P : Configuration n → Configuration n} {χ : Configuration n → ℝ}
variable {U H : Configuration n → Velocity}
variable {J : ℝ}

def gain (γ : ℝ) := (3+γ)/2
def power (γ : ℝ) (v : Velocity) := bracket v ^ (2 + gain γ)
def powerSum (γ : ℝ) (V : Configuration n) := ∑ i, power γ (V i)

theorem gain_pos (hγ : VerySoft γ) : 0 < gain γ := by
  unfold gain
  linarith [hγ.1]

theorem choose_power (hγ : VerySoft γ) : ∃ k : ℕ, 0 < k ∧ 2 + gain γ ≤ gain γ * k := by
  have hd := gain_pos hγ
  obtain ⟨k,hk⟩ := exists_nat_gt ((2 + gain γ)/gain γ)
  have hp := (div_lt_iff₀ hd).mp hk
  exact ⟨k,Nat.cast_pos.mp ((by positivity : (0:ℝ) < (2 + gain γ)/gain γ).trans hk),
    by rw [mul_comm]; exact hp.le⟩

theorem power_scalar (hk : 2 + gain γ ≤ gain γ * k) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x ^ (2 + gain γ) ≤ y⁻¹ * x ^ (5 + γ) + y^k := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hq : 0 < y := zero_lt_one.trans_le hy
  rcases le_total y (x ^ gain γ) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_inv_mul_iff₀ hq]
    refine (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ x ^ (2+gain γ))).trans_eq ?_
    rw [← Real.rpow_add hp]
    congr 1
    unfold gain
    ring
  · apply le_add_of_nonneg_of_le (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le hx hk).trans ?_
    rw [Real.rpow_mul_natCast hp.le]
    exact pow_le_pow_left₀ (by positivity) h k

theorem power_sum (hk : 2 + gain γ ≤ gain γ * k) (hn : 0 < n) (V : Configuration n) :
    powerSum γ V ≤ kept γ V + n * energyMean V^k := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    power_scalar hk (bracket_ge_one (V i)) (energyMean_one hn V)
  simpa only [powerSum,power,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,kept,portion,energyMean,inv_div,high] using hh

theorem power_continuous (γ : ℝ) : Continuous (power γ) :=
  (show Continuous bracket by unfold bracket; fun_prop).rpow_const fun v => Or.inl (bracket_pos v).ne'

theorem power_nn (γ : ℝ) (v : Velocity) : 0 ≤ power γ v :=
  Real.rpow_nonneg (bracket_pos _).le _

theorem power_expected (hz : Chain b γ f I Z) (hf : TwoGaussians f c C a A)
    (hk : 0 < k) (hk' : 2 + gain γ ≤ gain γ * k)
    (hn : 2 ≤ n) (ht : 0 ≤ t) :
    Expected volume (fun V => powerSum γ V * Z n t V)
      (expect (Z n t) (kept γ) + n * reserve k f) := by
  obtain ⟨_,_,hw⟩ := hz.equation
  have hl := (hw _ hn).law t ht
  have hi := kept_integrable hz.density (energy_int hz.density hf) hl (by omega) hz.soft
  have hj := power_bound hz.density (moment_int hz.density hf
    (show 0 < 2*k by omega)) hl (by omega)
  have hu := (Expected.add (show Expected volume (fun V => kept γ V * Z n t V)
    (expect (Z n t) (kept γ)) from ⟨hi,le_rfl⟩) hj)
  have hc : Continuous (powerSum (n := n) γ) :=
    continuous_finset_sum _ fun i _ => (power_continuous γ).comp (continuous_apply i)
  have he : ∀ᵐ V ∂volume, powerSum γ V * Z n t V ≤
      kept γ V * Z n t V + n * energyMean V ^ k * Z n t V := by
    filter_upwards [hl.bounds] with V hV
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (power_sum hk' (by omega) V) hV.1
  have hx : Integrable (fun V => powerSum γ V * Z n t V) := by
    refine hu.integrable.mono' (hc.aestronglyMeasurable.mul hl.integrable.aestronglyMeasurable) ?_
    filter_upwards [hl.bounds,he] with V hV h
    exact (Real.norm_of_nonneg (mul_nonneg
      (Finset.sum_nonneg fun i _ => power_nn γ (V i)) hV.1)).trans_le h
  exact ⟨hx,(integral_mono_ae hx hu.integrable he).trans hu.le⟩

end Late
end FengWangKac.Boltzmann
