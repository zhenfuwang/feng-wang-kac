import FengWangKac.BoltzmannSoftReference
import FengWangKac.BoltzmannLinearGibbs
import FengWangKac.BoltzmannDecayingBalance

/-! # Uniform production estimates and control of the unmatched entropy rate -/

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
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}

/-- The desired estimate only concerns a single regular time slice on a bounded
invariant set. The constant must work simultaneously for all cutoffs and particle numbers. -/
def SoftProduction (b : Angular) (γ a m L K : ℝ) : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {ε : ℝ}, GoodCut b ε →
    ∀ {f : Velocity → ℝ}, RegularSlice f a m L →
    ∀ {S : Set (Configuration n)} {R : ℝ}, Sector S R →
    ∀ {x : State n}, SectorLaw S x → ∀ k : Fin n,
    production (cutoff b γ ε) x f k ≤ K*(normalizedEntropy x (tensorDensity f)+(n:ℝ)⁻¹)

def softBias (a m L γ : ℝ) (b : Angular) (ε : ℝ) :=
  softError a m L γ b ε * energyFactor (thermalScale a*L) (1/(2*a))

theorem softBias_limit (hb : b.Folded) (hl : -3 ≤ γ) (a m L : ℝ) :
    Tendsto (softBias a m L γ b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [zero_mul] using
    (softError_limit hb hl a m L).mul_const (energyFactor (thermalScale a*L) (1/(2*a)))

theorem RegularSlice.bias_bound (h : RegularSlice f a m L) (he : GoodCut b ε)
    (hl : -3 ≤ γ) (hγ : γ ≤ 0) (hF : EntropyPair F (tensorDensity f))
    (hs : ExchangeableDensity F) (k : Fin n) :
    |marginalMean F k (fun v => projection (cutoff b γ ε) f v - softQ b γ f v / f v)| ≤
      softBias a m L γ b ε * (normalizedEntropy F (tensorDensity f)+1) := by
  apply h.bounds.marginal_error h.density hF hs
    (softError_nonneg h.temperature h.bound_pos.le he.range.1.le)
  intro v
  rw [softQ,mul_div_cancel_right₀ _ (h.density.pos v).ne']
  exact h.cutoff_error_uniform he hl hγ v

theorem SoftProduction.rate (hp : SoftProduction b γ a m L K) (hn : 2 ≤ n)
    (he : GoodCut b ε) (hl : -3 ≤ γ) (hγ : γ ≤ 0)
    (hd : softBias a m L γ b ε ≤ (n:ℝ)⁻¹)
    (h : RegularSlice f a m L) (hs : Sector S R) (hx : SectorLaw S x) (k : Fin n) :
    entropyRate (cutoff b γ ε) x f (fun v => softQ b γ f v / f v) k ≤
      (K+1)*(normalizedEntropy x (tensorDensity f)+(n:ℝ)⁻¹) := by
  have hF := hx.entropy hs h.density h.bounds
  have h₀ := hF.entropy_nonneg
  have hi := h.bias_bound he hl hγ hF hx.symmetric k
  have hj := (le_abs_self _).trans (hi.trans
    (mul_le_mul_of_nonneg_right hd (add_nonneg h₀ zero_le_one)))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [entropyRate,add_mul,one_mul]
  refine add_le_add (hp hn he h hs hx k) (hj.trans ?_)
  rw [mul_add,mul_one]
  exact add_le_add (mul_le_of_le_one_left h₀ (inv_le_one_of_one_le₀ hn')) le_rfl

end FengWangKac.Boltzmann
