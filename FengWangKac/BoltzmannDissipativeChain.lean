import FengWangKac.BoltzmannDissipativeDerivative

/-! # Dissipative comparison on a positive-time interval -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Dissipative
open JointEntropyPair Sharp Sums InformationTheory LongTime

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
open Sharp.Rosenthal Restart
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

/-- At a given particle count and truncation level, only the existence of a
comparison at almost every time is needed. No selection of a measurable
family of charges is required. -/
structure Payable (W : Rate) (u : ℝ → Velocity → ℝ) (s T : ℝ) (n r : ℕ)
    (J E : ℝ → ℝ) : Prop where
  finite : IntegrableOn E (Ioc 0 (T-s))
  nonneg : ∀ t, 0 ≤ E t
  compare : ∀ᵐ t ∂volume.restrict (Ioc 0 (T-s)), ∃ D₀, Charge (u (t+s)) D₀ ∧
    excessCost W D₀ (u (t+s)) n (r * J t) ≤ E t

def traceMoment (P : Scheme b γ f) (B₀ : Fluctuation.Terminal n) (j : ℕ)
    (u : ℝ → Velocity → ℝ) (T : ℝ) : ℝ → ℝ :=
  if hn : 2 ≤ n then moment B₀ hn (approximate_bounded P.base.folded P.soft j) u T
  else fun _ => 0

theorem moment_chain (h : P.Limit φ u) (hp : ∀ t ≥ 0, PositiveDensity (u t))
    (hs : 0 ≤ s) (hT : s ≤ T) (hn : 2 ≤ n) (B₀ : Fluctuation.Terminal n)
    (j r : ℕ) {E : ℝ → ℝ} (hi : IntegrableOn J (Ioc 0 (T-s)))
    (hj : ∀ᵐ y ∂volume.restrict (Ioc 0 (T-s)), 0 ≤ J y)
    (he : Payable (full b γ) u s T n r J E) :
    Chain (fun t => traceMoment P B₀ j u T (t+s)) (accumulated J) (T-s) r
      (accumulated E (T-s) + totalGap b γ u s T n j) := by
  let hw := approximate_bounded P.base.folded P.soft j
  let Y := E
  let G := shiftGap b γ u s j
  let D := fun y => Y y + n * (G y / 2)
  have hg := shift_int h hs T j
  have hd : IntegrableOn D (Ioc 0 (T-s)) :=
    he.finite.add ((Integrable.div_const hg _).const_mul _)
  have ha : accumulated D (T-s) = accumulated E (T-s) +
      totalGap b γ u s T n j := by
    unfold D accumulated
    rw [integral_add he.finite ((Integrable.div_const hg _).const_mul _),integral_const_mul,integral_div]
    rfl
  have hf (t) (ht : t ∈ Ioo 0 (T-s)) : t+s ∈ Ioo 0 T :=
    ⟨add_pos_of_pos_of_nonneg ht.1 hs,lt_sub_iff_add_lt.mp ht.2⟩
  simp only [traceMoment,dif_pos hn,← ha]
  refine signed_chain ?_ (sub_nonneg.mpr hT) ?_ ?_ hi hj hd ?_ ?_
  · exact (moment_cont B₀ hn hw h T).comp (continuous_id.add continuous_const).continuousOn
      (fun t ht => ⟨add_nonneg ht.1 hs,le_sub_iff_add_le.mp ht.2⟩)
  · intro t ht
    exact DifferentiableAt.comp (g := moment B₀ hn hw u T) (f := fun x => x+s) t
      (moment_derivative B₀ hn hw h (hf t ht) (hp _ (hf t ht).1.le)).differentiableAt
      (differentiableAt_id.add_const s)
  · intro t ht
    have hu := hp _ (add_nonneg ht.1 hs)
    rw [moment_eq _ _ _ hu.integrable (le_sub_iff_add_le.mp ht.2)]
    exact integral_nonneg fun _ => mul_nonneg (tensorDensity_pos hu.pos _).le (sq_nonneg _)
  · intro t
    exact add_nonneg (he.nonneg t) (mul_nonneg (by positivity)
      (div_nonneg (discrepancy_nonneg _ _ _) (by positivity)))
  filter_upwards [time_interior (T-s),he.compare] with t ht hd₀
  obtain ⟨D₀,hD,hp'⟩ := hd₀
  rw [deriv_comp_add_const]
  exact (hD.derivative h (hf t ht) (hp _ (hf t ht).1.le) hn hw B₀ _).trans
    (add_le_add le_rfl (add_le_add hp' le_rfl))

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
