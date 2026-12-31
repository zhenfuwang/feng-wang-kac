import FengWangKac.BoltzmannPairLimitStatistic

/-! # Pair statistics and the law of the first two labels -/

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
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Comparison

def read (J : Pair → ℝ) (v : Configuration 2) := J (extract 0 1 v)

theorem read_test (hJ : Test J₁ M) : Test (read J₁) M :=
  ⟨hJ.measurable.comp (continuous_extract 0 1).measurable,hJ.nonneg,fun _ => hJ.bound _⟩

theorem mean_label (hn : 2 ≤ n) (he : ExchangeableDensity X₁)
    (hf : PositiveDensity f) (hF : EntropyPair X₁ (tensorDensity f))
    (hJ : Test J₁ M) (hij : i₁ ≠ i₂) :
    (∫ V, X₁ V * J₁ (extract i₁ i₂ V)) =
      ∫ V, marginalDensity hn X₁ V * read J₁ V := by
  let e : Fin 2 ↪ Fin n := ⟨![i₁,i₂],by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hij]⟩
  have hM : 0 < M+1 := by linarith [hJ.nonneg]
  have h := he.all_marginals hF hf hn e (fun V => read J₁ V / (M+1))
    ((read_test hJ).measurable.div_const _) (fun V => by
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hM]
      exact div_le_one_of_le₀ (by linarith [(read_test hJ).bound V]) hM.le)
  simp only [div_mul_eq_mul_div,integral_div] at h
  simp_rw [mul_comm (X₁ _),mul_comm (marginalDensity hn X₁ _)]
  exact (div_left_inj' hM.ne').mp h

theorem marginal_mean (hn : 2 ≤ n) (he : ExchangeableDensity X₁)
    (hf : PositiveDensity f) (hF : EntropyPair X₁ (tensorDensity f))
    (hJ : Test J₁ M) :
    mean X₁ J₁ = (1/2) * ∫ V, marginalDensity hn X₁ V * read J₁ V := by
  let m := ∫ V, marginalDensity hn X₁ V * read J₁ V
  rw [mean_eq hJ hF.integrable_left]
  have hp : pairs (fun i j => ∫ V, X₁ V * J₁ (extract i j V)) =
      pairs (fun _ _ : Fin n => m) := by
    exact le_antisymm (pairs_mono fun i j h => (mean_label hn he hf hF hJ h.ne).le)
      (pairs_mono fun i j h => (mean_label hn he hf hF hJ h.ne).ge)
  rw [hp,constant_pairs,normalization]
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n:ℝ) ≠ 0 := by linarith
  have h₂ : (n:ℝ)-1 ≠ 0 := by linarith
  change _ = 1/2 * m
  field_simp

theorem read_tensor (hf : (∫ v, f v) = 1) (J : Pair → ℝ) :
    (∫ V, tensorDensity f V * read J V) = ∫ p, product f f p * J p := by
  simp_rw [mul_comm (tensorDensity f _),mul_comm (product f f _)]
  exact product_pair_integral (i := (0:Fin 2)) (j := 1) (by decide) hf J

end Comparison

end Continuation.PairLimit
end FengWangKac.Boltzmann
