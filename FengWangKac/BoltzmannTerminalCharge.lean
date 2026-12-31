import FengWangKac.BoltzmannTerminalPrice

/-! # A scale invariant comparison that controls normalized product entropies -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}

theorem charge_limit (hf : Base f a d) (hg : Enclosed f g a d B)
    (hs : ∀ n, Enclosed f (seq n) a d B)
    (ht : ∀ᵐ v ∂volume, Tendsto (fun n => seq n v) atTop (𝓝 (g v))) :
    Tendsto (fun n => charge f (seq n)) atTop (𝓝 (charge f g)) := by
  have he : Tendsto (fun n => velocityEntropy f (seq n)) atTop (𝓝 (velocityEntropy f g)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ((hs n).log_int hf).1)
      (hf.envelope_int B) (fun n => ae_of_all _ ((hs n).log_bound hf)) ?_
    filter_upwards [ht] with v hv
    have hl := hg.pos hf v
    exact Tendsto.const_mul _ ((tendsto_const_nhds.div hv hl.ne').log
      (div_pos (hf.positive.pos v) hl).ne')
  have hr : Tendsto (fun n => ∫ v, seq n v ^ 2 / f v) atTop (𝓝 (∫ v, g v ^ 2 / f v)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ((hs n).sq_int hf).1)
      (hf.positive.integrable.const_mul (B^2)) (fun n => ae_of_all _ ((hs n).sq_bound hf)) ?_
    filter_upwards [ht] with v hv
    exact (hv.pow 2).div_const _
  exact (he.const_mul 2).add (hr.log (hg.sq_pos hf).ne')

theorem charge_self (hf : Base f a d) : charge f f = 0 := by
  have hp (v : Velocity) := (hf.positive.pos v).ne'
  have he (v : Velocity) : f v ^ 2 / f v = f v := by rw [sq,mul_div_cancel_right₀ _ (hp v)]
  simp only [charge,velocityEntropy,div_self (hp _),he,hf.positive.mass,
    log_one,mul_zero,integral_zero,add_zero]

/-- One and the same scalar normalizes the comparison law in both terms.
Its logarithms cancel exactly at Rényi order two. -/
theorem charge_normalize (hf : Base f a d) (hg : Enclosed f g a d B) (hc : 0 < c) :
    charge f (fun v => g v / c) = charge f g := by
  have he : velocityEntropy f (fun v => g v / c) = velocityEntropy f g + log c := by
    have he (v : Velocity) : f v * log (f v / (g v / c)) =
        f v * log (f v / g v) + f v * log c := by
      rw [show f v / (g v / c) = f v / g v * c by simp only [div_eq_mul_inv, mul_inv,inv_inv]; ring,
        log_mul (div_pos (hf.positive.pos v) (hg.pos hf v)).ne' hc.ne',mul_add]
    simp only [velocityEntropy,he]
    rw [integral_add (hg.log_int hf) (hf.positive.integrable.mul_const _),
      integral_mul_const,hf.positive.mass,one_mul]
  have hr (v : Velocity) : (g v / c)^2 / f v = (g v ^ 2 / f v) / c^2 := by ring
  simp only [charge,he,hr]
  rw [integral_div,log_div (hg.sq_pos hf).ne' (sq_pos_of_pos hc).ne',log_pow]
  push_cast
  ring

end Continuation.Terminal
end FengWangKac.Boltzmann
