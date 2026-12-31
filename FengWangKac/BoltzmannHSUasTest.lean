import FengWangKac.BoltzmannHSUasProduct

/-! # Smooth tensor probes bounded in the hierarchy test class -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

def Testable (P : Configuration k → ℝ) : Prop :=
  ContDiff ℝ 2 P ∧ ∃ L M : ℝ, 0 ≤ M ∧ Lip P L ∧ ∀ V, ‖P V‖ ≤ M

theorem Testable.one (k : ℕ) : Testable (fun _ : Configuration k => (1:ℝ)) :=
  ⟨contDiff_const,0,1,zero_le_one,⟨le_rfl,continuous_const,fun _ _ => by simp⟩,fun _ => by simp⟩

theorem Testable.mul (hp : Testable P₀) (hq : Testable Q₀) :
    Testable (fun V => P₀ V * Q₀ V) := by
  obtain ⟨hr,L,M,hM,hl,hb⟩ := hp
  obtain ⟨hs,L',M',hM',hl',hb'⟩ := hq
  have hL := hl.nonneg
  have hL' := hl'.nonneg
  refine ⟨hr.mul hs,L*M'+M*L',M*M',by positivity,
    ⟨by positivity,hl.cont.mul hl'.cont,fun V W => ?_⟩,fun V => ?_⟩
  · rw [show P₀ V*Q₀ V-P₀ W*Q₀ W =
      (P₀ V-P₀ W)*Q₀ V+P₀ W*(Q₀ V-Q₀ W) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add
      (mul_le_mul (hl.modulus _ _) (hb' _) (norm_nonneg _) (by positivity))
      (mul_le_mul (hb _) (hl'.modulus _ _) (norm_nonneg _) hM)).trans_eq (by ring)
  rw [norm_mul]
  exact mul_le_mul (hb _) (hb' _) (norm_nonneg _) hM

structure SmoothProbe (ψ : Velocity → ℝ) (K M : ℝ) : Prop extends Probe ψ K where
  regular : ContDiff ℝ 2 ψ
  range : ∀ v, ψ v ∈ Icc (0:ℝ) M

theorem SmoothProbe.coordinate (hp : SmoothProbe ψ K M) (i : Fin k) :
    Testable (fun V : Configuration k => ψ (V i)) := by
  have hM := (hp.range 0).1.trans (hp.range 0).2
  have hr := hp.regular.comp (contDiff_apply ℝ Velocity i (n := 2))
  refine ⟨hr,K,M,hM,⟨hp.nonneg,hr.continuous,fun V W => ?_⟩,fun V => ?_⟩
  · rw [Real.norm_eq_abs]
    exact (hp.bound _ _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (V-W) i) hp.nonneg)
  rw [Real.norm_of_nonneg (hp.range _).1]
  exact (hp.range _).2

theorem SmoothProbe.tensor (hp : SmoothProbe ψ K M) (k : ℕ) :
    Testable (tensorDensity (N := k) ψ) := by
  have hs (s : Finset (Fin k)) : Testable (fun V : Configuration k => ∏ i ∈ s, ψ (V i)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using Testable.one k
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hp.coordinate i).mul ih
  exact hs Finset.univ

theorem smooth_probe_kernel (n : ℕ) (hd : 0 < δ) :
    ∃ K, ∀ y, SmoothProbe (fun v => kernel (n+1) δ (y-v)) K (scale (n+1) δ) := by
  obtain ⟨K,h⟩ := probe_kernel n hd
  exact ⟨K,fun y => ⟨h y,(kernel_smooth _ _).comp (contDiff_const.sub contDiff_id),
    fun _ => kernel_range _ hd _⟩⟩

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
