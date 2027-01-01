import FengWangKac.BoltzmannLogMorreyTruncate

/-! # Continuation of the pressure bound without a regularity modulus in the constants -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}

theorem advance (hl : S.Limit φ u) (hk : 0 < κ) (hu : κ < 3)
    (hq : LogSolution b γ q₀ T c C a A L) (he : q₀ 0 = f)
    (hi : AllCuts f κ (B-1))
    (hgain : ∀ t ∈ Ioc (0:ℝ) T, (∀ z ∈ Icc (0:ℝ) t, AllCuts (u z) κ B) →
      AllCuts (u t) κ (B-1)) :
    ∀ t ∈ Icc (0:ℝ) T, AllCuts (u t) κ B := by
  obtain ⟨r,hr,hcut⟩ := uniform_cut hl hk hu hq he
  let K := r^(-κ)*S.modulus
  have hK : 0 < K := mul_pos (by positivity) S.modulus_pos
  let d := 1/2/K
  have hd : 0 < d := by unfold d; positivity
  have h₀ : AllCuts (u 0) κ (B-1) := by rwa [hl.initial]
  have step (n : ℕ) : ∀ t ∈ Icc (0:ℝ) T, t ≤ n*d → AllCuts (u t) κ B := by
    induction n with
    | zero =>
      intro t ht h
      rw [Nat.cast_zero,zero_mul] at h
      rw [le_antisymm h ht.1]
      exact fun _ hs x => (h₀ _ hs x).trans (sub_le_self _ zero_le_one)
    | succ n ih =>
      intro t ht h s hs x
      let z := min t (n*d)
      have hz : z ∈ Icc (0:ℝ) t := ⟨le_min ht.1 (by positivity),min_le_left _ _⟩
      have h₁ : AllCuts (u z) κ (B-1) := by
        rcases hz.1.eq_or_lt with h'|h'
        · rw [← h']; exact h₀
        exact hgain z ⟨h',hz.2.trans ht.2⟩ (fun w hw =>
          ih w ⟨hw.1,hw.2.trans (hz.2.trans ht.2)⟩ (hw.2.trans (min_le_right _ _)))
      have h₂ : t-z ≤ d := by
        rw [Nat.cast_succ,add_mul,one_mul] at h
        exact sub_le_comm.mp (by
          unfold z
          exact le_min (sub_le_self _ hd.le) (by linarith))
      have h₃ := (pressure_lip hl hk hr x).dist_le_mul t ht.1 z hz.1
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.2)] at h₃
      have h₄ : pressure (u t) r κ x - pressure (u z) r κ x ≤ 1/2 := by
        refine (le_abs_self _).trans (h₃.trans ?_)
        exact (mul_le_mul_of_nonneg_left h₂ hK.le).trans_eq (mul_div_cancel₀ _ hK.ne')
      linarith only [hcut t ht s hs x,h₁ _ hr x,h₄]
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (t/d)
  exact step n t ht ((div_lt_iff₀ hd).mp hn).le

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
