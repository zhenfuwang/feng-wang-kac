import FengWangKac.BoltzmannHSLnMonotone

/-! # Nonnegative entropy production with the physical vacuum convention -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



/-- A positive offset in both logarithms. -/
def smoothChange (δ a b : ℝ) := (1/4:ℝ)*(a-b)*(log (a+δ)-log (b+δ))

/-- Extended entropy production of a single collision, including
the normalization for ordered pairs and reversal. -/
def change (a b : ℝ) : ℝ≥0∞ :=
  ⨆ j, ENNReal.ofReal (smoothChange (fraction j) a b)

theorem smoothChange_neg (δ a b : ℝ) : smoothChange δ b a = smoothChange δ a b := by
  unfold smoothChange
  ring

theorem change_comm (a b : ℝ) : change a b = change b a := by
  unfold change
  exact iSup_congr (fun j => congrArg ENNReal.ofReal (smoothChange_neg _ _ _))

private theorem smoothChange_le_of_le (hδ : 0 ≤ δ) (ha : 0 < a) (hb : 0 < B) (hle : B ≤ a) :
    smoothChange δ a B ≤ smoothChange 0 a B := by
  have h : (a+δ)/(B+δ) ≤ a/B := by
    rw [div_le_div_iff₀ (by positivity) hb]
    linarith only [mul_le_mul_of_nonneg_right hle hδ]
  have he := Real.log_le_log (by positivity) h
  rw [log_div (by positivity) (by positivity),log_div ha.ne' hb.ne'] at he
  unfold smoothChange
  rw [add_zero,add_zero]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) (sub_nonneg.mpr hle))

theorem smoothChange_le (hδ : 0 ≤ δ) (ha : 0 < a) (hb : 0 < B) :
    smoothChange δ a B ≤ smoothChange 0 a B := by
  rcases le_total B a with h|h
  · exact smoothChange_le_of_le hδ ha hb h
  rw [smoothChange_neg,smoothChange_neg 0]
  exact smoothChange_le_of_le hδ hb ha h

theorem change_pos (ha : 0 < a) (hb : 0 < B) :
    change a B = ENNReal.ofReal (smoothChange 0 a B) := by
  refine le_antisymm (iSup_le (fun j => ENNReal.ofReal_le_ofReal
    (smoothChange_le (fraction_range j).1.le ha hb))) ?_
  have hh : ContinuousAt (fun δ => smoothChange δ a B) 0 := by
    unfold smoothChange
    fun_prop (disch := positivity)
  exact le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp
    (hh.tendsto.comp fraction_limit)) (fun j => le_iSup _ j)

theorem change_zero (a : ℝ) : change a a = 0 := by
  simp [change,smoothChange]

theorem change_vacuum (ha : 0 < a) : change a 0 = ⊤ := by
  have ht := Real.tendsto_log_nhdsGT_zero.comp
    (show Tendsto fraction atTop (𝓝[>] (0:ℝ)) from
      tendsto_nhdsWithin_iff.mpr ⟨fraction_limit,Eventually.of_forall fun n => (fraction_range n).1⟩)
  have hs : Tendsto (fun n => log (a + fraction n)) atTop (𝓝 (log (a+0))) :=
    (fraction_limit.const_add a).log (by positivity)
  have hc : Tendsto (fun n => smoothChange (fraction n) a 0) atTop atTop := by
    simp only [smoothChange,sub_zero,zero_add]
    apply Tendsto.const_mul_atTop (by positivity)
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [hs.eventually (Ici_mem_nhds (show log (a+0)-1 < log (a+0) by linarith)),
      ht.eventually (eventually_le_atBot (log (a+0)-1-K))] with n hn hn'
    dsimp only [Function.comp_def] at hn hn'
    linarith only [hn,hn']
  refine top_unique (le_of_tendsto' (ENNReal.tendsto_ofReal_atTop.comp hc)
    (fun j => le_iSup _ j))

end Continuation.Viscosity
end FengWangKac.Boltzmann
