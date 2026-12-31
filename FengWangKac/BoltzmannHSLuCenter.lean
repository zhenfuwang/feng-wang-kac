import FengWangKac.BoltzmannHSLuProbe

/-! # Variance of empirical averages with an arbitrary fixed center -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized Viscosity
open Partial.Smoothing
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ W' : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Action

def square (ψ : Velocity → ℝ) (x : ℝ) (V : Configuration n) :=
  (empiricalAverage ψ V - x)^2

theorem square_diff (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |(x-z)^2 - (y-z)^2| ≤ 4 * |x-y| := by
  rw [show (x-z)^2 - (y-z)^2 = (x-z + (y-z)) * (x-y) by ring,abs_mul]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  linarith only [hx,hy,hz,abs_sub x z,abs_sub y z]

theorem square_test (hp : Continuous ψ) (hb : ∀ v, |ψ v| ≤ 1)
    (hx : |x| ≤ 1) : Test (square (n := n) ψ x) 4 := by
  refine ⟨((continuous_empiricalAverage hp).sub continuous_const).measurable.pow_const _,
    by norm_num,fun V => ?_⟩
  have hh := (abs_sub (empiricalAverage ψ V) x).trans (add_le_add
    (abs_empiricalAverage_le hb V) hx)
  rw [square,abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans (by norm_num)

theorem centering (hp : Continuous ψ) (hb : ∀ v, |ψ v| ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hF : ParticleLaw f C a X₁) :
    |expectation X₁ (square ψ x) - expectation X₁ (square ψ y)| ≤ 4 * |x-y| := by
  have hi := hF.integrable
  have ht := square_test hp hb hx (n := n)
  have hs := square_test hp hb hy (n := n)
  refine (Comparison.test_change hi (hF.bounds.mono fun _ h => h.1) ht hs).trans ?_
  refine (integral_mono_ae (right_int hi (ht.measurable.sub hs.measurable).abs
    (fun V => by rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (ht.bound _) (hs.bound _))))
    (hi.mul_const (4*|x-y|)) ?_).trans_eq ?_
  · filter_upwards [hF.bounds] with V hv
    refine mul_le_mul_of_nonneg_left ?_ hv.1
    simp only [square,sub_sq_comm (empiricalAverage _ _)]
    exact square_diff hx hy (abs_empiricalAverage_le hb V)
  rw [integral_mul_const,hF.mass,one_mul]

theorem fixed_center (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : VerySoft γ) (hp : Continuous ψ) (hu : ∀ v, |ψ v| ≤ 1)
    (hψ : Small ψ B) (hx : |x| ≤ 1) (hs : 0 ≤ s) (ht : s ≤ t) :
    let X := particles hf hb hγ n
    |expectation (X t) (square ψ x) - expectation (X s) (square ψ x)| ≤
      2 * √(cost f * ((t-s)*(((4*B)^2/2*b.betaTwo)/2))) := by
  intro X
  let χ := fun r : ℝ => (r - x)^2
  obtain ⟨M,hM⟩ := scaled_test hp hu (χ := χ) ((continuous_id.sub continuous_const).pow 2) n
  have hh := full_rate hf hn hb hγ hM (fun _ hw =>
    scaled_carre hn hb hγ hw hu hψ (fun _ _ hj hk => square_diff hj hk hx)) hs ht
  simp only [mul_sub,scaled_mean hn] at hh
  exact hh

end Action

end Continuation.PairLimit
end FengWangKac.Boltzmann
