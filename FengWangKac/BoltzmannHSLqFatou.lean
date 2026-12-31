import FengWangKac.BoltzmannHSLqShield

/-! # A lower bound for limits of quadratic forms with singular coefficients -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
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



variable {a z : Ω → ℝ} {A Z : ℕ → Ω → ℝ} {K : ℝ≥0∞}

def squareIntegral (μ : Measure Ω) (V : Ω → Velocity) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖V x‖^2) ∂μ

theorem squareIntegral_eq (hv : MemLp V 2 μ) :
    squareIntegral μ V = ENNReal.ofReal (∫ x, ‖V x‖^2 ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv)
    (ae_of_all _ fun _ => sq_nonneg _)).symm

theorem Weak.square_le (h : Weak μ 𝒰 Vs V)
    (hb : ∀ᶠ n in (𝒰 : Filter ℕ), squareIntegral μ (Vs n) ≤ K) : squareIntegral μ V ≤ K := by
  by_cases hk : K = ⊤
  · exact hk.symm ▸ le_top
  rw [squareIntegral_eq h.limit,← ENNReal.ofReal_toReal hk,ENNReal.ofReal_le_ofReal_iff
    ENNReal.toReal_nonneg]
  apply h.lower
  filter_upwards [hb] with n hn
  rw [squareIntegral_eq (h.mem n),← ENNReal.ofReal_toReal hk,ENNReal.ofReal_le_ofReal_iff
    ENNReal.toReal_nonneg] at hn
  exact hn

def Reduces (μ : Measure Ω) (𝒰 : Ultrafilter ℕ)
    (Z : ℕ → Ω → ℝ) (z : Ω → ℝ) (Vs : ℕ → Ω → Velocity) (V : Ω → Velocity) : Prop :=
  ∀ k, Weak μ 𝒰 (fun n => reduce k (Z n) • Vs n) (reduce k z • V)

theorem Weak.reduce_scale (h : Weak μ 𝒰 Vs V) (hu : (𝒰 : Filter ℕ) ≤ atTop)
    (ha : Varying μ A a) (hz : Varying μ Z z)
    (h₁ : ∀ n x, |A n x| ≤ Z n x) (h₂ : ∀ x, |a x| ≤ z x) :
    Reduces μ 𝒰 Z z (fun n => A n • Vs n) (a • V) := by
  intro k
  simpa only [mul_smul] using h.scale hu (ha.reduce_scalar hz k h₁ h₂)

namespace Reduces

theorem add (h : Reduces μ 𝒰 Z z Vs V) (g : Reduces μ 𝒰 Z z Ws W) :
    Reduces μ 𝒰 Z z (fun n => Vs n + Ws n) (V+W) := by
  intro k
  simpa only [smul_add] using (h k).add (g k)

theorem sub (h : Reduces μ 𝒰 Z z Vs V) (g : Reduces μ 𝒰 Z z Ws W) :
    Reduces μ 𝒰 Z z (fun n => Vs n - Ws n) (V-W) := by
  intro k
  simpa only [smul_sub] using (h k).sub (g k)

theorem lower (h : Reduces μ 𝒰 Z z Vs V)
    (hb : ∀ᶠ n in (𝒰 : Filter ℕ), squareIntegral μ (Vs n) ≤ K) :
    squareIntegral μ V ≤ K := by
  have hh (k) : squareIntegral μ (reduce k z • V) ≤ K := by
    apply (h k).square_le
    filter_upwards [hb] with n hn
    refine le_trans (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal ?_)) hn
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖reduce k (Z n) x • Vs n x‖ ≤ ‖Vs n x‖
    rw [norm_smul,Real.norm_of_nonneg (reduce_range _ _ _).1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (reduce_range _ _ _).2
  let F (k : ℕ) (x : Ω) := ENNReal.ofReal (‖(reduce k z • V) x‖^2)
  have hm (k) : AEMeasurable (F k) μ :=
    (((h k).limit.aestronglyMeasurable.norm.aemeasurable).pow_const (2:ℕ)).ennreal_ofReal
  have ht (x) : Tendsto (fun k => F k x) atTop (𝓝 (ENNReal.ofReal (‖V x‖^2))) := by
    have ht := ((reduce_limit z x).smul_const (V x)).norm.pow 2
    rw [one_smul] at ht
    exact (ENNReal.continuous_ofReal.tendsto _).comp ht
  have he := lintegral_liminf_le' hm
  simp_rw [fun x => (ht x).liminf_eq] at he
  exact he.trans (liminf_le_of_frequently_le (Eventually.of_forall hh).frequently)

end Reduces

end Continuation.Viscosity
end FengWangKac.Boltzmann
