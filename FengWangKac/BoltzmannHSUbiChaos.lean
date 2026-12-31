import FengWangKac.BoltzmannHSUbiBounded

/-! # Weak hierarchy uniqueness and uniform chaos under an integrable power of the peak -/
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

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}

theorem inverseSquare_turns (H : S.Limit φ u) (ht : 0 ≤ t) (he : γ = -2) :
    Turns b γ (u t) (8*Fisher.information f*moment b) := by
  intro w
  refine ⟨fun s => 8*Fisher.information f*s,⟨S.base.first.const_mul _,?_⟩,?_⟩
  · rw [integral_const_mul,ClassicalUpgrade.moment]
  filter_upwards [angleMeasure_range S.base.folded] with s hs
  replace hs : FoldAngle s := hs
  have hp := (inverse_of_limit H ht).potential w
  refine expected_limit (V := fun n => rimBend (fraction n) (u t) w s) ?_ ?_ ?_
  · intro n
    have hm : Expected volume (rimPower (2*γ+2) (fraction n/2) (u t) w)
        (Fisher.information f) := by
      have hh := rimPower_pre (H.density _ ht) hp (show 2*γ+2 ≤ -2 by linarith)
        (half_pos (fraction_range n).1)
      rwa [show 2*γ+2-(-2) = 0 by linarith,Real.rpow_zero,one_mul] at hh
    exact (rimBend_limit H ht hm (fraction_range n).1 hs zero_lt_one).trans
      (le_of_eq (by rw [inv_one]; ring))
  · exact fun _ _ => rim_nn _ _ (abs_nonneg _)
  filter_upwards [spinLaw_pos γ] with X hX
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [fraction_limit.eventually (gt_mem_nhds hX)] with n hn
  rw [rimBend,rim,if_pos (hn.le.trans (le_abs_self _))]

theorem inverseSquare_rows (H : S.Limit φ u) (he : γ = -2) : Rows b γ u := by
  intro T _
  have hn : 0 ≤ Fisher.information f :=
    (integral_nonneg (fun _ => mul_nonneg (inverse_nn _) ((H.density 0 le_rfl).nonneg _))).trans
      (inverse_of_limit H le_rfl 0).le
  refine ⟨fun _ => 8*Fisher.information f*moment b,integrableOn_const measure_Ioc_lt_top.ne,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact ⟨mul_nonneg (by positivity) S.base.nonneg,Eventually.of_forall fun m =>
    (inverseSquare_turns H ht.1.le he).row_bound (approximate_bounded S.base.folded S.soft m)
      S.base.folded S.soft (H.density _ ht.1.le) (fraction_range m).1⟩

theorem split_exists (hA : 0 < A) (hν : ν₀ ∈ Ioo (0:ℝ) 1) (hu : 2*A < 2-ν₀) :
    ∃ κ ∈ Ioo (0:ℝ) 1, A ≤ κ ∧ κ ≤ 2*A ∧ ν₀ < splitExponent A κ := by
  have hd : 0 < 2-ν₀ := by linarith [hν.2]
  have h₁ : 2*A/(2-ν₀) < 1 := (div_lt_one hd).mpr hu
  have h₂ : 2*A/(2-ν₀) < 2*A :=
    (div_lt_iff₀ hd).mpr (by nlinarith [mul_pos hA (sub_pos.mpr hν.2)])
  obtain ⟨κ,hk,he⟩ := exists_between (lt_min h₁ h₂)
  have ha : A ≤ κ := le_trans ((le_div_iff₀ hd).mpr
    (by nlinarith [mul_pos hA hν.1])) hk.le
  have hp := hA.trans_le ha
  refine ⟨κ,⟨hp,lt_of_lt_of_le he (min_le_left _ _)⟩,ha,he.le.trans (min_le_right _ _),?_⟩
  have hh : 2*A/κ < 2-ν₀ := (div_lt_iff₀ hp).mpr (by linarith [(div_lt_iff₀ hd).mp hk])
  unfold splitExponent
  linarith only [hh]

theorem PeakControl.rows (hp : PeakControl (-γ-2) u) (H : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hr : ν₀ < 2*(γ+3)) :
    Rows b γ u := by
  rcases S.soft.2.eq_or_lt with he|he
  · exact inverseSquare_rows H he
  obtain ⟨κ,hκ,ha,hu,hv⟩ := split_exists (show 0 < -γ-2 by linarith)
    (show ν₀ ∈ Ioo (0:ℝ) 1 from ⟨hb.exponent.1,hν⟩) (by linarith)
  exact (hp.potential H hκ).rows H hb rfl hκ.1 ha hu hv

theorem PeakControl.chaos (hp : PeakControl (-γ-2) u) (H : S.Limit φ u)
    (hf : Appendix.Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hr : ν₀ < 2*(γ+3)) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    UniformChaos (particles hf.slice hb.folded hγ) u :=
  (hp.rows H hb hν hr).chaos H hf hb hν hγ hg hd

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
