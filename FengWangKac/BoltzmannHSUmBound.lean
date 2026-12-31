import FengWangKac.BoltzmannHSUmHeight

/-! # An eventual common upper bound from velocity L¹ convergence -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
/-- The comparison law can vary in time. -/
def Close (f : Velocity → ℝ) (Z δ : ℝ) : Prop :=
  ∃ g : Velocity → ℝ, Integrable g ∧ (∀ y, 0 ≤ g y) ∧ (∀ y, g y ≤ Z) ∧ velocityL1 f g ≤ δ

theorem stay_bounded (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hY : 0 < Y) (f : Velocity → ℝ) (Z U : ℝ) :
    ∃ M > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ ⦃b' : Angular⦄ ⦃γ Λ T c C a A L s : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      Dominates b b' Y → VerySoft γ → γ₀ ≤ γ →
      Fisher.SphereGap (unfolded b') Λ → γ^2 ≤ 4*Λ →
      LogSolution b' γ u T c C a A L → u 0 = f → s ∈ Icc 0 T →
      (∀ v, u s v ≤ U) → (∀ t ∈ Icc s T, Close (u t) Z δ) →
      ∀ t ∈ Icc s T, ∀ v, u t v ≤ M := by
  obtain ⟨γ₁,n,α,h⟩ := Damping.split_exists h₀
  obtain ⟨K,_,hk⟩ := Uniform.fisher_increment h₀ n (Fisher.information f) (moment 2 f)
  obtain ⟨M,hM,hU,δ,hδ,hm⟩ := uniform_height h hb (moment 2 f) (Fisher.cubicCap f)
    (moment (2*(n+6)) f + K) U Z Y hY
  refine ⟨M,hM,δ,hδ,?_⟩
  intro b' γ Λ T c C a A L s u ho hγ he hg hd hu h₀ hs hi hnear t ht v
  subst f
  obtain ⟨_,_,_,_,hb'⟩ := ho.power
  refine (Damping.below hu hb'.folded hγ hs hM (fun y => (hi y).trans_lt hU) ?_ t ht v).le
  intro r hr w hw hh
  have hr' : r ∈ Icc 0 T := ⟨hs.1.trans hr.1.le,hr.2⟩
  have hf := hu.slice r hr'
  have hK := hk hb' ⟨he,hγ.2⟩ hg hd hu le_rfl le_rfl r hr'
  have hn := h.degree
  obtain ⟨g,hi',hnn,hZ,hx⟩ := hnear r (Ioc_subset_Icc_self hr)
  exact hm ho hγ he hf ⟨weight_int hf (by omega),
    (Uniform.moment_le hf (by omega : 0 < 2 * (n+6)) (by omega)).trans hK⟩
    ⟨weight_int hf (by decide),
      (energy_conserved hf hu.initial (LongTime.moments hu hb'.folded hγ hr')).le⟩
    (Fisher.regular_cubic hu hb' hγ hg hd hr') hi' hnn hZ hx hw hh

theorem late_ceiling (H : Balance γ₀ ν₀ σ k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hY : 0 < Y) (f : Velocity → ℝ) (Z : ℝ) :
    ∃ M > (0:ℝ), ∃ r > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ ⦃b' : Angular⦄ ⦃γ Λ T c C a A L τ : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      Dominates b b' Y → VerySoft γ → γ₀ ≤ γ →
      Fisher.SphereGap (unfolded b') Λ → γ^2 ≤ 4*Λ →
      LogSolution b' γ u T c C a A L → u 0 = f → 0 ≤ τ → τ+r ≤ T →
      (∀ t ∈ Icc τ T, Close (u t) Z δ) → ∀ v, u T v ≤ M := by
  obtain ⟨X,_,r,hr,hh⟩ := uniform_recurrence H hb hY f
  obtain ⟨M,hM,δ,hδ,hm⟩ := stay_bounded H.soft hb hY f Z X
  refine ⟨M,hM,r,hr,δ,hδ,?_⟩
  intro b' γ Λ T c C a A L τ u ho hγ he hg hd hu h₀ hτ hT hs
  obtain ⟨s,ht,hx⟩ := hh ho hγ he hg hd hu h₀ τ hτ hT
  exact hm ho hγ he hg hd hu h₀ ⟨hτ.trans ht.1.le,ht.2⟩ hx
    (fun t hi => hs t ⟨ht.1.le.trans hi.1,hi.2⟩) T (right_mem_Icc.mpr ht.2)

end FengWangKac.Boltzmann.Continuation.Partial
