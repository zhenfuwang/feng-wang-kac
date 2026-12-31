import FengWangKac.BoltzmannLocalPartYoung

/-! # Local row estimates suffice for a sublinear squared kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.LocalPart
open JointEntropyPair Sharp Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart Dissipative
open Finset Screen Separation
variable {q₀ : Velocity → ℝ}
variable {K₁ : Pair → ℝ}
variable {K₀ : Pair → ℝ} {e₀ : ℕ → ℝ → ℝ}
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

variable {hg : PositiveDensity g}

theorem Bounds.mean (he : Bounds W hg n r α B L R) (hm : Measurable g) (hi : PairIntegrable W g) :
    (∫ p, localKernel W g r (radius n) L R p ∂pairReference hg) ∈ Set.Icc (0:ℝ) (n:ℝ)⁻¹ := by
  have hx : (∫ p, closePair (radius n) p ∂pairReference hg) ≤ B * (n:ℝ)⁻¹ := by
    have ha := (close_test (radius n)).integ (pairReference hg)
    rw [integral_prod _ ha]
    refine (integral_mono ha.integral_prod_left (integrable_const (B*(n:ℝ)⁻¹))
      (fun v => (he.close v).le)).trans_eq (by simp)
  have hB : 0 < B := zero_lt_one.trans_le he.size
  rw [local_mean hg hm hi,← mul_assoc]
  have hp : 0 ≤ ∫ p, closePair (radius n) p ∂pairReference hg :=
    integral_nonneg fun _ => (closePair_range _ _).1
  refine ⟨mul_nonneg he.cutoff.1 hp,(mul_le_mul he.cutoff.2 hx hp (by positivity)).trans ?_⟩
  rw [← mul_assoc,show 1/(4*B)*B = 1/4 by field_simp]
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

theorem Bounds.patch (he : Bounds W hg n r α B L R) (hn : 0 < n) (hα : 0 ≤ α)
    (hm : Measurable g) (hi : PairIntegrable W g) :
    Patch (hg.law : Measure Velocity) n (saving α) (localKernel W g r (radius n) L R)
      (localProjection W g r R) :=
  ⟨he.test hn hα hm,local_symm W g r (radius n) L R,he.uniform hn hα,he.moment hn hα hm,
    he.mean hm hi,measurable_const.mul (measurable_projection hg hm _),local_zero hg hm hi r R,
    ae_of_all _ (he.difference hn hα hm)⟩

theorem Bounds.split (he : Bounds W hg n r α B L R) (hn : 2 ≤ n) (hα : 0 ≤ α)
    (hm : Measurable g) (hi : PairIntegrable W g) (hr : 0 < R)
    (hquad : ∀ p, speed p ≤ radius n → Dissipative.coefficient W (slow g (radius n)) g p ≤ L)
    (hsq : SquareAt (W.far r) g R) (ht : R * tailAt (W.far r) g R n ≤ A) :
    Separation.Split W g n (saving α) R A :=
  LocalPart.split hg hm hi hn hr he.radius_le hquad (he.patch (by omega) hα hm hi) hsq ht

end Continuation.Fluctuation.LocalPart
end FengWangKac.Boltzmann
