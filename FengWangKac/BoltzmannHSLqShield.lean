import FengWangKac.BoltzmannHSLqTensor

/-! # Common truncation for unbounded coefficients on the four collision legs -/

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



variable {a b c d z : Ω → ℝ} {A B C D Z : ℕ → Ω → ℝ} {K : ℝ}

structure Varying (μ : Measure Ω) (A : ℕ → Ω → ℝ) (a : Ω → ℝ) : Prop where
  measurable : ∀ n, Measurable (A n)
  limit : Measurable a
  tends : ∀ᵐ x ∂μ, Tendsto (fun n => A n x) atTop (𝓝 (a x))

namespace Varying

theorem mul (h : Varying μ A a) (g : Varying μ B b) :
    Varying μ (fun n => A n * B n) (a*b) := by
  refine ⟨fun n => (h.measurable n).mul (g.measurable n),h.limit.mul g.limit,?_⟩
  filter_upwards [h.tends,g.tends] with x hx gx
  exact hx.mul gx

theorem div (h : Varying μ A a) (g : Varying μ B b) (hn : ∀ᵐ x ∂μ, b x ≠ 0) :
    Varying μ (fun n => A n / B n) (a/b) := by
  refine ⟨fun n => (h.measurable n).div (g.measurable n),h.limit.div g.limit,?_⟩
  filter_upwards [h.tends,g.tends,hn] with x hx gx hx'
  exact hx.div gx hx'

theorem add (h : Varying μ A a) (g : Varying μ B b) :
    Varying μ (fun n => A n + B n) (a+b) := by
  refine ⟨fun n => (h.measurable n).add (g.measurable n),h.limit.add g.limit,?_⟩
  filter_upwards [h.tends,g.tends] with x hx gx
  exact hx.add gx

theorem abs (h : Varying μ A a) :
    Varying μ (fun n x => |A n x|) (fun x => |a x|) :=
  ⟨fun n => (h.measurable n).abs,h.limit.abs,h.tends.mono (fun _ hx => hx.abs)⟩

theorem constant (r : ℝ) : Varying μ (fun _ _ => r) (fun _ => r) :=
  ⟨fun _ => measurable_const,measurable_const,ae_of_all _ fun _ => tendsto_const_nhds⟩

theorem sqrt (h : Varying μ A a) :
    Varying μ (fun n x => √(A n x)) (fun x => √(a x)) :=
  ⟨fun n => (h.measurable n).sqrt,h.limit.sqrt,h.tends.mono (fun _ hx => hx.sqrt)⟩

end Varying

def reduce (k : ℕ) (Z : Ω → ℝ) (x : Ω) := 1 / (1 + fraction k * |Z x|)

omit [MeasurableSpace Ω] in
theorem reduce_range (k : ℕ) (Z : Ω → ℝ) (x : Ω) : reduce k Z x ∈ Ioc 0 1 := by
  have hp := (fraction_range k).1
  exact ⟨by unfold reduce;positivity,
    div_le_self zero_le_one (le_add_of_nonneg_right (by positivity))⟩

omit [MeasurableSpace Ω] in
theorem reduce_limit (Z : Ω → ℝ) (x : Ω) : Tendsto (fun k => reduce k Z x) atTop (𝓝 1) := by
  have hh := (fraction_limit.mul_const |Z x|).const_add 1
  rw [zero_mul,add_zero] at hh
  simpa only [div_one] using (tendsto_const_nhds (x := (1:ℝ))).div hh one_ne_zero

omit [MeasurableSpace Ω] in
theorem reduce_le (k : ℕ) (z : Ω → ℝ) (x : Ω) (hx : |a x| ≤ z x) :
    |(reduce k z * a) x| ≤ 1 / fraction k := by
  have hp := (fraction_range k).1
  rw [Pi.mul_apply,abs_mul,abs_of_pos (reduce_range _ _ _).1]
  have hh := mul_le_mul_of_nonneg_left (hx.trans (le_abs_self _)) hp.le
  unfold reduce
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hp]
  linarith only [hh]

theorem Varying.reduce_scalar (h : Varying μ A a) (g : Varying μ Z z) (k : ℕ)
    (h₁ : ∀ n x, |A n x| ≤ Z n x) (h₂ : ∀ x, |a x| ≤ z x) :
    Scalar μ (fun n => reduce k (Z n) * A n) (reduce k z * a) (1 / fraction k) := by
  have hs : Varying μ (fun n => reduce k (Z n)) (reduce k z) := by
    refine (Varying.constant 1).div ((Varying.constant 1).add
      ((Varying.constant (fraction k)).mul g.abs)) ?_
    filter_upwards with x
    have hp := (fraction_range k).1
    positivity
  have hv := hs.mul h
  exact ⟨hv.measurable,hv.limit,fun n x => reduce_le k (Z n) x (h₁ n x),
    fun x => reduce_le k z x (h₂ x),hv.tends⟩

end Continuation.Viscosity
end FengWangKac.Boltzmann
