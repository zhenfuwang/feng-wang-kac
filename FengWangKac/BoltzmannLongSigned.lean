import FengWangKac.BoltzmannLongQuadratic

/-! # A signed comparison inequality for the difference of two product entropies -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}

theorem tilt_entropy (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hi : 0 < renyiMoment r f g) (F : Configuration n → ℝ) (V : Configuration n) :
    let P := fun X : Configuration n => tensorDensity (renyiIntegrand r f g) X /
      (renyiMoment r f g)^n
    entropyDensity F P V =
      (1+r) * entropyDensity F (tensorDensity f) V -
      r * entropyDensity F (tensorDensity g) V + F V * (n * log (renyiMoment r f g)) := by
  dsimp only [entropyDensity]
  by_cases h : F V = 0
  · simp [h]
  have hx := tensorDensity_pos hf.pos V
  have hy := tensorDensity_pos hg.pos V
  have ht := mul_pos hx (exp_pos (r * log (tensorDensity f V / tensorDensity g V)))
  rw [tensorDensity_renyiIntegrand hf hg,log_div h (div_pos ht (pow_pos hi _)).ne',
    log_div ht.ne' (pow_pos hi _).ne',log_mul hx.ne' (exp_pos _).ne',
    log_pow,log_exp,log_div h hx.ne',log_div h hy.ne',log_div hx.ne' hy.ne']
  ring

theorem signed (hn : 0 < n) (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hi : 0 < renyiMoment r f g)
    (hF : EntropyPair F (tensorDensity f)) (hG : EntropyPair F (tensorDensity g)) :
    r * (normalizedEntropy F (tensorDensity g) - normalizedEntropy F (tensorDensity f)) ≤
      normalizedEntropy F (tensorDensity f) + log (renyiMoment r f g) := by
  let m := renyiMoment r f g
  let P (X : Configuration n) := tensorDensity (renyiIntegrand r f g) X / m^n
  have hp : EntropyPair F P := by
    refine ⟨hF.nonneg,ae_of_all _ fun V => ?_,hF.mass,?_,?_⟩
    · exact div_pos (tensorDensity_pos (fun v => mul_pos (hf.pos v) (exp_pos _)) V)
        (pow_pos hi _)
    · unfold P
      rw [integral_div,integral_tensorDensity]
      exact div_self (pow_pos hi _).ne'
    · refine (((hF.integrable.const_mul (1+r)).sub
        (hG.integrable.const_mul r)).add (hF.integrable_left.mul_const (n * log m))).congr ?_
      exact ae_of_all _ fun V => (tilt_entropy hf hg hi F V).symm
  have h := hp.entropy_nonneg
  have he (V : Configuration n) : entropyDensity F P V =
      (1+r)*entropyDensity F (tensorDensity f) V - r*entropyDensity F (tensorDensity g) V +
        F V * (n*log m) := tilt_entropy hf hg hi F V
  unfold normalizedEntropy at *
  simp_rw [he] at h
  have hsub : Integrable (fun V => (1+r)*entropyDensity F (tensorDensity f) V -
      r*entropyDensity F (tensorDensity g) V) :=
    (hF.integrable.const_mul (1+r)).sub (hG.integrable.const_mul r)
  rw [integral_add hsub
    (hF.integrable_left.mul_const _),integral_sub (hF.integrable.const_mul _)
      (hG.integrable.const_mul _),integral_const_mul,integral_const_mul,
    integral_mul_const,hF.mass] at h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold m at h
  field_simp at h ⊢
  linarith only [h]

end LongTime

end FengWangKac.Boltzmann
