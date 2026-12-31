import FengWangKac.BoltzmannFifthLimit

/-! # Powers of the empirical energy under the conserved joint law -/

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

def energyMean (V : Configuration n) := FengWangKac.energy V / n
def reserve (k : ℕ) (f : Velocity → ℝ) := ∫ v, bracket v^(2*k) * f v

theorem energyMean_one (hn : 0 < n) (V : Configuration n) : 1 ≤ energyMean V :=
  (one_le_div (Nat.cast_pos.mpr hn)).mpr (energy_ge_count V)

theorem jensen_energy (hn : 0 < n) (k : ℕ) (V : Configuration n) :
    n * energyMean V^k ≤ ∑ i, bracket (V i)^(2*k) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hu : ∑ _ : Fin n, (n:ℝ)⁻¹ = 1 := by simp [hp.ne']
  have hj := (convexOn_pow (𝕜 := ℝ) k).map_sum_le
    (p := fun i : Fin n => bracket (V i)^2)
    (fun _ _ => inv_nonneg.mpr hp.le) hu (fun _ _ => mem_Ici.mpr (sq_nonneg _))
  simp only [smul_eq_mul,← Finset.mul_sum,← pow_mul] at hj
  rw [energyMean,div_eq_inv_mul]
  exact (le_inv_mul_iff₀ hp).mp hj

theorem power_initial (hf : PositiveDensity f) (hi : Integrable (fun v => bracket v^(2*k) * f v))
    (hn : 0 < n) : Expected volume (fun V : Configuration n =>
      n * energyMean V^k * tensorDensity f V) (n * reserve k f) := by
  have hm (i : Fin n) := tensorDensity_coordinate (g := fun v => bracket v^(2*k))
    hf.integrable hf.mass hi i
  have hs : Expected volume (fun V : Configuration n =>
      (∑ i, bracket (V i)^(2*k)) * tensorDensity f V) (n * reserve k f) := by
    simp only [Finset.sum_mul]
    refine ⟨integrable_finset_sum _ (fun j _ => (hm j).1),?_⟩
    rw [integral_finset_sum _ (fun j _ => (hm j).1)]
    simp [fun i => (hm i).2,reserve]
  have hc : Continuous (energyMean (n := n)) := contDiff_energy.continuous.div_const _
  have hpos (V : Configuration n) : 0 ≤ (n:ℝ) * energyMean V^k * tensorDensity f V :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (zero_le_one.trans (energyMean_one hn V)) _)) (tensorDensity_pos hf.pos _).le
  have hh V := mul_le_mul_of_nonneg_right (jensen_energy hn k V) (tensorDensity_pos hf.pos V).le
  have hi' : Integrable (fun V : Configuration n => n * energyMean V^k * tensorDensity f V) := by
    refine hs.integrable.mono' ((continuous_const.mul (hc.pow k)).aestronglyMeasurable.mul
      (tensorDensity_integrable hf.integrable).aestronglyMeasurable) ?_
    exact ae_of_all _ fun V => (Real.norm_of_nonneg (hpos V)).trans_le (hh V)
  exact ⟨hi',(integral_mono hi' hs.integrable hh).trans hs.le⟩

theorem power_bound (hf : PositiveDensity f) (hi : Integrable (fun v => bracket v^(2*k) * f v))
    (hl : ParticleLaw f C a F) (hn : 0 < n) :
    Expected volume (fun V => n * energyMean V^k * F V) (n * reserve k f) := by
  have he := power_initial hf hi hn
  have hu := tensorDensity_integrable (N := n) hf.integrable
  have hp := ae_of_all volume fun V : Configuration n => (tensorDensity_pos hf.pos V).le
  have hv := hl.bounds.mono fun _ hw => hw.1
  let H := fun p : Velocity × ℝ => (n:ℝ) * (((n:ℝ) + p.2) / n)^k
  have hm : Measurable H := by unfold H; fun_prop
  have heq (V : Configuration n) : n * energyMean V^k = H (momentumEnergy V) := by
    simp only [energyMean,energy_eq_momentumEnergy,H]
  simp_rw [heq] at he ⊢
  constructor
  · rw [← integrable_momentumEnergyLaw_iff hl.integrable hv hm,hl.joint,
      integrable_momentumEnergyLaw_iff hu hp hm]
    exact he.integrable
  · rw [← integral_momentumEnergyLaw hl.integrable hv hm,hl.joint,
      integral_momentumEnergyLaw hu hp hm]
    exact he.le

end Late
end FengWangKac.Boltzmann
