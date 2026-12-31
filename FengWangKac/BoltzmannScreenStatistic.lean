import FengWangKac.BoltzmannScreenProjection

/-! # Dominating a pair statistic by a centered part and a sum of independent terms -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Screen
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
open Finset
variable {K₀ : Pair → ℝ} {e₀ : ℕ → ℝ → ℝ}
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

variable [IsProbabilityMeasure μ]

theorem stat_upper (hn : 2 ≤ n) (hv : ∀ᵐ p ∂μ.prod μ,
    G₀ p ≤ R * (K₀ p + (h p.1 + h p.2))) :
    ∀ᵐ V ∂law μ n, stat n G₀ V ≤ R * (stat n K₀ V + ∑ i, h (V i)) := by
  have ha : ∀ᵐ V ∂law μ n, ∀ i j : Fin n, i < j →
      G₀ (V i,V j) ≤ R * (K₀ (V i,V j) + (h (V i) + h (V j))) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i < j
    · exact ((Sums.pair_law hij.ne μ).quasiMeasurePreserving.ae hv).mono
        (fun _ hV _ => hV)
    · exact ae_of_all _ fun _ hi => False.elim (hij hi)
  filter_upwards [ha] with V hV
  have hp : 0 < (n:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hm := pairs_mono hV
  rw [← pairs_mul, Sums.pairs_add, pair_projection (fun i => h (V i))] at hm
  refine (mul_le_mul_of_nonneg_left hm (inv_pos.mpr hp).le).trans_eq ?_
  rw [mul_left_comm,mul_add,inv_mul_cancel_left₀ hp.ne']
  rfl

omit [IsProbabilityMeasure μ] in
theorem stat_measurable (hm : Measurable G₀) (n : ℕ) :
    Measurable (fun V : Configuration n => stat n G₀ V) := by
  unfold stat Sums.pairSum
  simp_rw [← sum_edges]
  fun_prop

omit [IsProbabilityMeasure μ] in
theorem adjusted_measurable (hg : PositiveDensity g) (hm : Measurable g)
    (W : Rate) (hd : Charge g D₀) : Measurable (adjusted W D₀ g) := by
  have hr : Measurable (rateIntegral W D₀) :=
    ((W.measurable.mul hd.measurable).stronglyMeasurable.integral_prod_right'
      (ν := surface)).measurable
  have hp := measurable_projection hg hm W
  exact ((hr.div ((hm.comp measurable_fst).mul (hm.comp measurable_snd))).sub
    (hp.comp measurable_fst)).sub (hp.comp measurable_snd)

theorem upper (hn : 2 ≤ n) (hr : 0 ≤ R) (hs : 0 ≤ s)
    (hm : Measurable G₀) (hc : Centered μ K₀) (hd : Drift μ n h)
    (hh : Expected (μ.prod μ) (fun p => K₀ p ^ 2) 1)
    (ht : Sample.pairTail μ n K₀ ≤ A)
    (hu : ∀ᵐ p ∂μ.prod μ, G₀ p ≤ R * (K₀ p + (h p.1 + h p.2))) :
    Expected (law μ n) (fun V => max (stat n G₀ V - R*(513*s)) 0)
      (R * (2*Sample.signCost s + 16*Sample.cost n A)) := by
  have ha := Sample.bound hc hn hh ht hs
  have hb := hd.tail (by omega) s
  have hz := (ha.add hb).scale hr
  refine (hz.trans (show R * (Sample.signCost s + 16 * Sample.cost n A + Sample.signCost s)
      ≤ R * (2*Sample.signCost s + 16*Sample.cost n A) from le_of_eq (by ring))).mono_ae
    (((stat_measurable hm n).sub_const _).max measurable_const)
    (ae_of_all _ (fun _ => le_max_right _ _)) ?_
  filter_upwards [stat_upper hn hu] with V hV
  refine max_le ?_ (mul_nonneg hr (add_nonneg (le_max_right _ _) (le_max_right _ _)))
  refine (sub_le_sub hV (le_refl (R*(513*s)))).trans ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [le_abs_self (stat n K₀ V),
      le_max_left (|stat n K₀ V| - 512*s) 0,
      le_max_left ((∑ i, h (V i)) - s) 0]) hr

end Continuation.Fluctuation.Screen
end FengWangKac.Boltzmann
