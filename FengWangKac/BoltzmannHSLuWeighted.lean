import FengWangKac.BoltzmannHSLuIntegrated
import Mathlib.Analysis.Normed.Group.Tannery

/-! # A bounded weighted sum of integrated empirical variances -/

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

theorem enumeration_exists :
    ∃ e : ℕ → (Velocity → ℝ) × ℕ, fixedTests ×ˢ univ = range e :=
  (fixedTests_countable.prod countable_univ).exists_eq_range
    ⟨(windowTest 0,0),Or.inl ⟨0,rfl⟩,mem_univ _⟩

def enumeration := Classical.choose enumeration_exists

theorem enumerated (k : ℕ) : (enumeration k).1 ∈ fixedTests := by
  have he : fixedTests ×ˢ univ = range enumeration := Classical.choose_spec enumeration_exists
  have hh : enumeration k ∈ fixedTests ×ˢ univ := he.symm ▸ mem_range_self k
  exact hh.1

def share (k : ℕ) := (1/2:ℝ)^k / (8*((enumeration k).2+1:ℝ))

theorem share_pos (k : ℕ) : 0 < share k := by
  unfold share
  positivity

def component (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) (n k : ℕ) :=
  share k * ∫ t in (0:ℝ)..((enumeration k).2:ℝ), variance Z u (enumeration k).1 n t

/-- The test weights depend only on the chosen countable enumeration, common
to all collision kernels, densities and particle numbers. -/
def aggregate (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) (n : ℕ) :=
  ∑' k, component Z u n k

def quota (k : ℕ) := 1/2 * (1/2:ℝ)^k

theorem quota_summable : Summable quota :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left _

theorem quota_sum : ∑' k, quota k = 1 := by
  unfold quota
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem component_bound (hP : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hn : 2 ≤ n) (k : ℕ) :
    component (particles hf hb hγ) u n k ∈ Icc 0 (quota k) := by
  let m := (enumeration k).2
  let ψ := (enumeration k).1
  let Z := particles hf hb hγ
  have hp := fixed_probe (enumerated k)
  obtain ⟨_,hm⟩ := variance_modulus hP hf hb hγ hp
  have ht := Nat.cast_nonneg (α := ℝ) m
  have hi := hm.integrable hn le_rfl ht
  have hN : 0 < n := by omega
  refine ⟨mul_nonneg (share_pos k).le (intervalIntegral.integral_nonneg ht
    (fun _ h => variance_nonneg (family_law hf hb hγ h.1).1 hN ψ u)),?_⟩
  have hu : (∫ t in (0:ℝ)..(m:ℝ), variance Z u ψ n t) ≤ ∫ _ in (0:ℝ)..(m:ℝ), (4:ℝ) := by
    refine intervalIntegral.integral_mono_on ht hi intervalIntegrable_const ?_
    intro t ht
    exact (le_abs_self _).trans (variance_bound (family_law hf hb hγ ht.1).1
      (hP.density _ ht.1) hN hp)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hu
  refine (mul_le_mul_of_nonneg_left hu (share_pos k).le).trans ?_
  change (1/2:ℝ)^k / (8*((m:ℝ)+1)) * ((m:ℝ)*4) ≤ 1/2 * (1/2:ℝ)^k
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [show 0 ≤ (1/2:ℝ)^k by positivity]

theorem aggregate_bound (hP : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hn : 2 ≤ n) :
    aggregate (particles hf hb hγ) u n ∈ Icc (0:ℝ) 1 := by
  have h := component_bound hP hf hb hγ hn
  have hi := Summable.of_nonneg_of_le (fun k => (h k).1) (fun k => (h k).2) quota_summable
  exact ⟨tsum_nonneg (fun k => (h k).1),
    (hi.tsum_le_tsum (fun k => (h k).2) quota_summable).trans_eq quota_sum⟩

end Action

end Continuation.PairLimit
end FengWangKac.Boltzmann
