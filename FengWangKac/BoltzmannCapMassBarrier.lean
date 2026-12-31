import FengWangKac.BoltzmannCapMassDerivative
import FengWangKac.BoltzmannHSEasComparison

/-! # Simultaneous backward propagation of a family of inequalities -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

open scoped NNReal

theorem backward_step {Y : ℝ → ℝ} {k : ℝ≥0} (hst : s ≤ T)
    (hy : LipschitzOnWith k Y (Icc s T))
    (hd : ∀ᵐ t ∂volume.restrict (Ioc s T), -deriv Y t ≤ D) :
    Y s ≤ Y T + D*(T-s) := by
  obtain ⟨hi,he⟩ := integral_derivative_ae hst hy (lip_deriv hy)
  rw [intervalIntegral.integral_of_le hst] at he
  have h := integral_mono_ae
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hi).neg
    (integrableOn_const (C := D) measure_Ioc_lt_top.ne) hd
  simp only [Pi.neg_apply,integral_neg,he,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc_of_le hst] at h
  linarith only [h]

theorem backward_family {ι : Type*} {Y : ι → ℝ → ℝ} {A : ι → ℝ} {k : ℝ≥0}
    (hb : 0 < B) (ha : ∀ i, B ≤ A i) (hk : 0 < k)
    (hy : ∀ i, LipschitzOnWith k (Y i) (Icc s T))
    (hT : ∀ i, Y i T ≤ A i)
    (hgain : ∀ a ∈ Icc s T, (∀ t ∈ Icc a T, ∀ i, Y i t ≤ A i) →
      ∀ i, Y i a ≤ (3/4)*A i) :
    ∀ t ∈ Icc s T, ∀ i, Y i t ≤ A i := by
  let d := B/(4*(k:ℝ))
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hd : 0 < d := by unfold d; positivity
  have aux (n : ℕ) : ∀ t ∈ Icc s T, T-t ≤ n*d → ∀ i, Y i t ≤ A i := by
    induction n with
    | zero =>
      intro t ht h
      rw [Nat.cast_zero,zero_mul] at h
      rw [le_antisymm ht.2 (sub_nonpos.mp h)]
      exact hT
    | succ n ih =>
      intro t ht h i
      let z := min T (t+d)
      have h₁ : t ≤ z := le_min ht.2 (le_add_of_nonneg_right hd.le)
      have hz : z ∈ Icc s T := ⟨ht.1.trans h₁,min_le_left _ _⟩
      have h₂ : T-z ≤ n*d := by
        rw [Nat.cast_succ,add_mul,one_mul] at h
        rcases le_total T (t+d) with h'|h'
        · rw [show z = T from min_eq_left h',sub_self]
          positivity
        rw [show z = t+d from min_eq_right h']
        linarith
      have h₃ := hgain z hz (fun a ha => ih a ⟨hz.1.trans ha.1,ha.2⟩
        ((sub_le_sub_left ha.1 _).trans h₂)) i
      have h₄ := (hy i).dist_le_mul t ht z hz
      rw [Real.dist_eq,Real.dist_eq,abs_sub_comm t z,abs_of_nonneg (sub_nonneg.mpr h₁)] at h₄
      have h₅ : (k:ℝ)*(z-t) ≤ B/4 := by
        refine (mul_le_mul_of_nonneg_left (show z-t ≤ d by
          linarith [show z ≤ t+d from min_le_right _ _]) hk'.le).trans_eq ?_
        unfold d
        field_simp
      linarith only [h₃,(abs_le.mp h₄).2,h₅,ha i]
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt ((T-t)/d)
  exact aux n t ht ((div_le_iff₀ hd).mp hn.le)

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
