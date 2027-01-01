import FengWangKac.BoltzmannHSUvResponse

/-! # Recovering the entropy drop from interval bounds on fixed dual tests -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
open Viscosity
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
variable {K₀ D₀ : ℝ} {f₀ f₁ g₀ g₁ ψ : Velocity → ℝ} {W : Rate}
variable {z : Event} {H : Event → ℝ} {R₀ : ℕ → Rate}
variable {e : ℕ → ℝ → ℝ}

def Lower (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (e : ℕ → ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ (H : Event → ℝ) (M : ℝ), Test H M →
    ∀ δ ∈ Ioc (0:ℝ) (π/2), ∀ R : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      (∫ r in s..t, response (u r) (observable (window b γ δ R) H)) - ε ≤ e n s - e n t

def readout (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (a : ℝ) (j : ℕ) (r : ℝ) :=
  response (u r) (observable (window b γ (fraction j) j) (exactTest (u a) j))

theorem readout_continuous (h : S.Limit φ u) (ha : 0 ≤ a) (j : ℕ) :
    ContinuousOn (readout b γ u a j) (Ici 0) :=
  response_continuous h ((exactTest_test (h.density a ha).measurable j).observable
    (window_rate S.base.folded S.soft j))

theorem real_production (h : S.Limit φ u) :
    ContinuousOn (fun r => (Viscosity.production b γ (u r)).toReal) (Ici 0) :=
  (StrongLimit.diagonal_continuous h).neg.congr fun _ hr =>
    (neg_eq_iff_eq_neg.mpr (StrongLimit.rate_eq h hr)).symm

def LowerOn (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (e : ℕ → ℝ → ℝ)
    (s t : ℝ) : Prop :=
  ∀ (H : Event → ℝ) (M : ℝ), Test H M → ∀ δ ∈ Ioc (0:ℝ) (π/2),
    ∀ R : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      (∫ r in s..t, response (u r) (observable (window b γ δ R) H)) - ε ≤ e n s - e n t

theorem restricted_on (h : S.Limit φ u) (he : LowerOn b γ u e s t) (hs : 0 ≤ s)
    (ht : s ≤ t) (ha : 0 ≤ a)
    (hh : ∀ r ∈ Icc s t, (Viscosity.production b γ (u r)).toReal - δ ≤ readout b γ u a j r)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      boltzmannEntropy (u s) - boltzmannEntropy (u t) - δ * (t-s) - ε ≤ e n s - e n t := by
  have h₁ : IntervalIntegrable (readout b γ u a j) volume s t :=
    ((readout_continuous h ha j).mono
      (show Icc s t ⊆ Ici 0 from fun _ hr => hs.trans hr.1)).intervalIntegrable_of_Icc ht
  have h₂ := h.dissipative.production_integrable hs ht
  have hi : IntegrableOn (fun _ => δ) (Ioc s t) := integrableOn_const measure_Ioc_lt_top.ne
  have hd := integral_mono_ae (h₂.sub hi)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp h₁)
    ((ae_restrict_mem measurableSet_Ioc).mono (fun r hr => hh r ⟨hr.1.le,hr.2⟩))
  have hj := he _ _ (exactTest_test (h.density a ha).measurable j)
    (fraction j) (fraction_small j) j ε hε
  filter_upwards [hj] with n hn
  rw [intervalIntegral.integral_of_le ht] at hn
  refine le_trans (sub_le_sub_right ?_ ε) hn
  refine le_trans (le_of_eq ?_) hd
  simp only [Pi.sub_apply]
  rw [integral_sub h₂ hi,setIntegral_const,volume_real_Ioc_of_le ht,smul_eq_mul,
    StrongLimit.entropy_balance_real h hs ht,mul_comm δ]

theorem restricted (h : S.Limit φ u) (he : Lower b γ u e) (hs : 0 ≤ s)
    (ht : s ≤ t) (ha : 0 ≤ a)
    (hh : ∀ r ∈ Icc s t, (Viscosity.production b γ (u r)).toReal - δ ≤ readout b γ u a j r)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      boltzmannEntropy (u s) - boltzmannEntropy (u t) - δ * (t-s) - ε ≤ e n s - e n t :=
  restricted_on h (he s t hs ht) hs ht ha hh hε

theorem gluing_from {e : ℕ → ℝ → ℝ} (h : S.Limit φ u)
    (he : ∀ x y : ℝ, s ≤ x → x ≤ y → y ≤ t → LowerOn b γ u e x y)
    (hs : 0 ≤ s) (ht : s ≤ t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, boltzmannEntropy (u s) - boltzmannEntropy (u t) - ε ≤ e n s - e n t := by
  let δ := ε/(2*(1+(t-s)))
  have ht' : 0 < 1+(t-s) := by linarith
  have hδ : 0 < δ := by unfold δ; positivity
  let c := fun i : Icc s t × ℕ =>
    {r : Icc s t | (Viscosity.production b γ (u r)).toReal - δ <
      readout b γ u i.1 i.2 r}
  have sub : Icc s t ⊆ Ici 0 := fun _ hr => hs.trans hr.1
  have hc₁ (i) : IsOpen (c i) := by
    have ha : 0 ≤ (i.1:ℝ) := sub i.1.property
    exact isOpen_lt ((continuousOn_iff_continuous_restrict.mp ((real_production h).mono sub)).sub continuous_const)
      (continuousOn_iff_continuous_restrict.mp ((readout_continuous h ha i.2).mono sub))
  have hc₂ : univ ⊆ ⋃ i, c i := by
    intro r _
    obtain ⟨j,hj⟩ := ((window_saturation h (t := (r : ℝ)) (sub r.property)).eventually
      (lt_mem_nhds (sub_lt_self _ hδ))).exists
    exact mem_iUnion.mpr ⟨(r,j),hj⟩
  obtain ⟨p,hp₀,hp,⟨m,hm⟩,hcover⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc ht hc₁ hc₂
  have reach (k : ℕ) (y : ℝ) (hy : 0 < y) :
      ∀ᶠ n in atTop,
        boltzmannEntropy (u s) - boltzmannEntropy (u (p k)) - δ * ((p k:ℝ)-s) - y ≤
        e n s - e n (p k) := by
    induction k generalizing y with
    | zero =>
      refine Eventually.of_forall fun n => ?_
      rw [hp₀]
      linarith
    | succ k ih =>
      obtain ⟨i,hi⟩ := hcover k
      have hv : (p k:ℝ) ≤ p (k+1) := hp (Nat.le_succ k)
      have hx (r) (hr : r ∈ Icc (p k:ℝ) (p (k+1):ℝ)) :
          (Viscosity.production b γ (u r)).toReal - δ ≤
            readout b γ u i.1 i.2 r := by
        have hr' : r ∈ Icc s t :=
          ⟨(p k).property.1.trans hr.1,hr.2.trans (p (k+1)).property.2⟩
        exact (hi (a := ⟨r,hr'⟩) ⟨hr.1,hr.2⟩).le
      have hj := restricted_on h (he _ _ (p k).property.1 hv (p (k+1)).property.2)
        (sub (p k).property) hv (sub i.1.property) hx (half_pos hy)
      filter_upwards [ih (y/2) (half_pos hy),hj] with n hl hr
      linarith only [hl,hr]
  have hct : δ*(t-s) ≤ ε/2 := by
    exact (mul_le_mul_of_nonneg_left (show t-s ≤ 1+(t-s) by linarith) hδ.le).trans_eq
      (by unfold δ; field_simp)
  filter_upwards [reach m (ε/2) (half_pos hε)] with n hn
  rw [hm m le_rfl] at hn
  linarith only [hn,hct]

theorem gluing_on {e : ℕ → ℝ → ℝ} (h : S.Limit φ u)
    (he : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ t → LowerOn b γ u e x y)
    (hs : 0 ≤ s) (ht : s ≤ t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, boltzmannEntropy (u s) - boltzmannEntropy (u t) - ε ≤ e n s - e n t :=
  gluing_from h (fun x y hx => he x y (hs.trans hx)) hs ht hε

theorem gluing {e : ℕ → ℝ → ℝ} (h : S.Limit φ u)
    (he : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ (H : Event → ℝ) (M : ℝ), Test H M →
      ∀ δ ∈ Ioc (0:ℝ) (π/2), ∀ R : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
        (∫ r in s..t, response (u r) (observable (window b γ δ R) H)) - ε ≤ e n s - e n t)
    (hs : 0 ≤ s) (ht : s ≤ t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, boltzmannEntropy (u s) - boltzmannEntropy (u t) - ε ≤ e n s - e n t :=
  gluing_on h (fun x y hx hxy _ => he x y hx hxy) hs ht hε

end FengWangKac.Boltzmann.Continuation.PairLimit
