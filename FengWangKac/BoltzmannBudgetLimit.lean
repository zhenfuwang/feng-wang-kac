import FengWangKac.BoltzmannProductionBudget
import FengWangKac.BoltzmannEntropyRemoval

/-! # Restoring the discarded mass and passing to the noncutoff particle law -/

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
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}

theorem tail_exp_inv (hn : 0 < n) : exp (-2*(n:ℝ)) ≤ (n:ℝ)⁻¹ := by
  rw [neg_mul,exp_neg]
  apply inv_anti₀ (by positivity)
  linarith only [add_one_le_exp (2*(n:ℝ)),show (0:ℝ) ≤ n by positivity]

theorem VerySoft.nonpos (hγ : VerySoft γ) : γ ≤ 0 := by linarith only [hγ.2]

theorem ProductionBudget.truncated (h : ProductionBudget b γ u T (tailLevel C a) n rate source)
    (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ) (hn : 2 ≤ n)
    (he : GoodCut b ε) (hd : densityCutError L C a γ b ε ≤
      (n:ℝ)⁻¹*gaussianFloor c A (√(tailLevel C a*n))) (ht : t ∈ Icc 0 T) :
    let X := hu.initial.datum.truncated hn he.folded hγ.nonpos ε t
    EntropyPair X (tensorDensity (u t)) ∧ normalizedEntropy X (tensorDensity (u t)) ≤
      (3/(n:ℝ) + ∫ r in (0:ℝ)..t, source r)*exp (∫ r in (0:ℝ)..t, rate r) +
        tailError c C a A/(n:ℝ) := by
  have hf := hu.initial
  have hg := hu.slice t ht
  let hw := (he.part hγ).bounded
  have hx := hf.datum.low_law hf.density hf.bounds hn
  have hs := lowEnergy_sector (tailLevel C a) n
  have hy := hx.flow hs hn hw ht.1
  have hz := hy.entropy hs hg.density hg.bounds
  have hh := hf.datum.bounded_comparison hn hw ht.1 hg.density hg.bounds hz
  dsimp only [GaussianDatum.truncated]
  rw [regularized_eq hn he.folded hγ.nonpos he.range.1 he.range.2]
  have he' := tail_exp_inv (show 0 < n by omega)
  have hi : entropyScale (hf.datum.low n) (u 0) ≤ 3/(n:ℝ) := by
    rw [entropyScale,div_eq_mul_inv]
    linarith only [hf.datum.low_initial hf.density hn,he']
  refine ⟨hh.1,hh.2.trans (add_le_add ?_ ?_)⟩
  · have hc := h.balance hu hγ hn he hx hd ht
    refine le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ (n:ℝ)⁻¹)) (hc.trans ?_)
    exact mul_le_mul_of_nonneg_right (add_le_add hi le_rfl) (exp_pos _).le
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left he' hg.bounds.tailError_pos.le

theorem ProductionBudget.entropy (h : ProductionBudget b γ u T (tailLevel C a) n rate source)
    (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : b.Folded) (hn : 2 ≤ n) (ht : t ∈ Icc 0 T) :
    let X := hu.initial.datum.solution hn hb hγ.nonpos t
    EntropyPair X (tensorDensity (u t)) ∧ normalizedEntropy X (tensorDensity (u t)) ≤
      (3/(n:ℝ) + ∫ r in (0:ℝ)..t, source r)*exp (∫ r in (0:ℝ)..t, rate r) +
        tailError c C a A/(n:ℝ) := by
  refine hu.initial.datum.entropy_limit hn hb hγ.nonpos ht.1 (Q := fun _ => u t)
    (hu.slice t ht).density (fun _ => tendsto_const_nhds) ?_ tendsto_const_nhds
  have hp := hu.initial.bounds.floor_pos (√(tailLevel C a*n))
  have hn' : 0 < n := by omega
  filter_upwards [eventually_good_cut hb,(densityCutError_limit hb hγ L C a).eventually
    (Iic_mem_nhds (mul_pos (by positivity : 0 < (n:ℝ)⁻¹) hp))] with ε he hd
  exact h.truncated hu hγ hn he hd ht

end FengWangKac.Boltzmann
