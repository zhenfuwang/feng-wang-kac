import FengWangKac.BoltzmannHSLqMoving

/-! # Variable scalar coefficients in the weak convergence of vector fields -/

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



variable {a : Ω → ℝ} {as : ℕ → Ω → ℝ}

structure Scalar (μ : Measure Ω) (as : ℕ → Ω → ℝ) (a : Ω → ℝ) (C : ℝ) : Prop where
  measurable : ∀ n, Measurable (as n)
  limit : Measurable a
  bound : ∀ n x, |as n x| ≤ C
  upper : ∀ x, |a x| ≤ C
  tends : ∀ᵐ x ∂μ, Tendsto (fun n => as n x) atTop (𝓝 (a x))

theorem Scalar.strong (h : Scalar μ as a C) (hv : MemLp V 2 μ) :
    Tendsto (fun n => vec μ (as n • V)) atTop (𝓝 (vec μ (a • V))) := by
  have hm (n) := smul_l2 (h.measurable n) (h.bound n) hv
  have hl := smul_l2 h.limit h.upper hv
  have hi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  refine strong_vec (Vs := fun n => as n • V) hm hl ?_
  rw [← integral_zero Ω ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (((hm n).aestronglyMeasurable.sub hl.aestronglyMeasurable).norm.aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable)
    (hi.const_mul ((C+C)^2)) ?_ ?_
  · intro n
    filter_upwards with x
    change ‖‖as n x • V x - a x • V x‖^2‖ ≤ (C+C)^2 * ‖V x‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _),← sub_smul,norm_smul,mul_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (h.bound n x) (h.upper x))) _) (sq_nonneg _)
  filter_upwards [h.tends] with x hx
  have ht := (((hx.smul_const (V x)).sub_const (a x • V x)).norm.pow 2)
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at ht
  exact ht

theorem Weak.scale (h : Weak μ 𝒰 Vs V) (hu : (𝒰 : Filter ℕ) ≤ atTop)
    (ha : Scalar μ as a C) :
    Weak μ 𝒰 (fun n => as n • Vs n) (a • V) := by
  have hm (n) := smul_l2 (ha.measurable n) (ha.bound n) (h.mem n)
  have hl := smul_l2 ha.limit ha.upper h.limit
  refine ⟨hm,hl,?_,?_⟩
  · obtain ⟨K,hK⟩ := h.bound
    exact ⟨|C| * K,fun n => (smul_bound (ha.measurable n) (ha.bound n) (h.mem n)).trans
      (mul_le_mul_of_nonneg_left (hK n) (abs_nonneg C))⟩
  intro y
  have hW := Lp.memLp y
  have ht := h.moving hu (Ws := fun n => as n • (⇑y))
    (fun n => smul_l2 (ha.measurable n) (ha.bound n) hW)
    (smul_l2 ha.limit ha.upper hW) (ha.strong hW)
  have he (V : Ω → Velocity) (b : Ω → ℝ) (hb : MemLp (b • V) 2 μ) :
      ⟪vec μ (b • V),y⟫_ℝ = ∫ x, ⟪V x,(b • (⇑y)) x⟫_ℝ ∂μ := by
    conv_lhs => rhs;rw [← vec_recover y]
    rw [vec_inner hb hW]
    apply integral_congr_ae
    filter_upwards with x
    change ⟪b x • V x,y x⟫_ℝ = ⟪V x,b x • y x⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right]
  simpa only [fun n => he _ _ (hm n),he _ _ hl] using ht


end Continuation.Viscosity
end FengWangKac.Boltzmann
