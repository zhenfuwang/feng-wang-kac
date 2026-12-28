import FengWangKac.BoltzmannFisherWeights

/-! # Finite radial Fisher cost without removing the speed singularity -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mismatch_log (ha : 0 < a) (hd : 0 < d) :
    mismatch a d ≤ (a+d) * (log d - log a)^2 := by
  have he : |a-d| ≤ (a+d)*|log d-log a| := by
    refine abs_le.mpr ⟨?_,?_⟩
    · rw [neg_le,neg_sub]
      exact upper_log_gap hd ha (le_add_of_nonneg_left ha.le)
    rw [abs_sub_comm]
    exact upper_log_gap ha hd (le_add_of_nonneg_right hd.le)
  rw [mismatch,div_le_iff₀ (add_pos ha hd)]
  have h := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [mul_pow,sq_abs,sq_abs] at h
  exact h.trans_eq (by ring)

theorem remainder_nonneg (hf : PositiveDensity f) (γ : ℝ) (x : Event) :
    0 ≤ remainder γ f x :=
  mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _)
    (add_pos (product_pos hf _) (product_pos hf _)).le)

theorem remainder_bound (hf : LogSlice f c C a A L) (γ : ℝ) (p : Pair) (σ : Direction) :
    remainder γ f (p,σ) ≤ (4*γ^2*C^2*L^2) * (pairBell a p * pairSize p ^ 1) *
      (1-cosine p σ) := by
  have hp := product_pos hf.density p
  have hq := product_pos hf.density (after (p,σ))
  have ht := zero_le_one.trans (pairSize_one p)
  have he : 0 ≤ pairBell a p := (exp_pos _).le
  have hi := sub_nonneg.mpr (dot_le (incoming p) σ)
  rw [pow_one]
  by_cases hz : speed p = 0
  · change (γ/speed p)^2 * _ ≤ _ * (1-dot (incoming p) σ)
    rw [hz,div_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    positivity
  have h₁ := mismatch_log hp hq
  rw [← Real.log_div hq.ne' hp.ne'] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hf.log_shift p σ) 2
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt ht,shift_square] at h₂
  have h₃ : product f f p + product f f (after (p,σ)) ≤ 2*C^2*pairBell a p := by
    rw [mul_assoc,two_mul]
    exact add_le_add (hf.bounds.pair_upper p) (hf.bounds.outgoing_upper (p,σ))
  refine (mul_le_mul_of_nonneg_left (h₁.trans
    (mul_le_mul h₃ h₂ (sq_nonneg _) (by positivity))) (sq_nonneg (γ/speed p))).trans_eq ?_
  change _ = _ * (1-dot (incoming p) σ)
  field_simp
  ring

theorem remainder_integrable (hf : Datum f C a L) (hb : b.Folded) (hγ : VerySoft γ) :
    Integrable (remainder γ f) (full b γ).law := by
  refine grazing_integrable (m₀ := 1) hb hf.decay hγ (measurable_remainder hf γ)
    (by positivity : 0 ≤ 4*γ^2*C^2*L^2) (fun x => ?_)
  rw [abs_of_nonneg (remainder_nonneg hf.density _ _)]
  exact remainder_bound hf.slice γ _ _

end Fisher

end FengWangKac.Boltzmann
