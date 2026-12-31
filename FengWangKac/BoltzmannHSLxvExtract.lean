import FengWangKac.BoltzmannHSLxvModulus

/-! # Diagonal extraction of all scalar tracks on a compact time interval -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

variable {a₁ : ℝ → Control} {P₁ : ℕ → Observable}
variable {a₂ : ℕ → ℝ → Control} {W₀ : Dynamics b γ}

variable {μ : Measure Ω} {A₂ : ℕ → Ω → ℝ}
open TopologicalSpace Metric

theorem Selection.track_bound (h : Selection b γ f P₁ T u K L a₂)
    (W : Dynamics b γ) (p : Observable) :
    ∃ M, ∀ n, ∀ t ∈ Icc 0 T, track b γ f (a₂ n) p t ∈ Icc (-M) M := by
  obtain ⟨N,hN,hh⟩ := h.forward W p zero_lt_one
  refine ⟨|scalar p.ψ f| + N*T + L,fun n t ht => abs_le.mp ?_⟩
  have hn := hh n 0 ⟨le_rfl,ht.1.trans ht.2⟩ t ht
  rw [show track b γ f (a₂ n) p 0 = scalar p.ψ f by simp [track],
    Real.norm_eq_abs, abs_le] at hn
  have hu := mul_le_mul_of_nonneg_left ht.2 hN
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (scalar p.ψ f),neg_le_abs (scalar p.ψ f)]

theorem Selection.diagonal (h : Selection b γ f P₁ T u K L a₂)
    (W : Dynamics b γ) (hT : 0 ≤ T) (hL : 0 < L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t ∈ Icc 0 T, ∀ i,
      CauchySeq (fun n => track b γ f (a₂ (φ n)) (P₁ i) t) := by
  haveI : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,le_rfl,hT⟩⟩
  let d := denseSeq (Icc (0:ℝ) T)
  let X (n : ℕ) (p : ℕ × ℕ) := track b γ f (a₂ n) (P₁ p.1) (d p.2)
  choose M hm using fun i => h.track_bound W (P₁ i)
  have hc : IsCompact {w : ℕ × ℕ → ℝ | ∀ p, w p ∈ Icc (-M p.1) (M p.1)} :=
    isCompact_pi_infinite (s := fun p : ℕ × ℕ => Icc (-M p.1) (M p.1)) (fun _ => isCompact_Icc)
  have hx (n) : X n ∈ {w : ℕ × ℕ → ℝ | ∀ p, w p ∈ Icc (-M p.1) (M p.1)} :=
    fun p => hm p.1 n _ (d p.2).property
  obtain ⟨z,_,φ,hφ,ht⟩ := hc.tendsto_subseq hx
  refine ⟨φ,hφ,fun t ht' i => Metric.cauchySeq_iff.mpr fun ε hε => ?_⟩
  have he : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,hh⟩ := h.modulus W (P₁ i) hL he
  obtain ⟨j,hj⟩ := (denseRange_denseSeq (Icc (0:ℝ) T)).exists_dist_lt ⟨t,ht'⟩ hδ
  let s := (d j).val
  have hts : dist t s < δ := hj
  have hp n := hh (φ n) s (d j).property t ht' hts
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (tendsto_pi_nhds.mp ht (i,j)).cauchySeq _ he
  refine ⟨N,fun m hm n hn => ?_⟩
  exact (dist_triangle4 _ _ _ _).trans_lt
    (by have hb := add_lt_add (add_lt_add (hp m) (hN m hm n hn))
          (show dist _ _ < ε/3 from (dist_comm _ _).trans_lt (hp n))
        exact hb.trans_eq (by ring))

end Transport
end FengWangKac.Boltzmann
