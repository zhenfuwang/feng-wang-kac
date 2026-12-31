import FengWangKac.BoltzmannDissipativeEndpoints

/-! # Applying the squared comparison to the physical particle law -/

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

/-- The positive part is tested after exploiting reversibility. Its
comparison function may depend on the particle count and the level. -/
structure Window (W : Rate) (u : ℝ → Velocity → ℝ) (s T : ℝ)
    (size : ℕ → ℕ) (J : ℝ → ℝ) (E : ℕ → ℕ → ℝ → ℝ) : Prop where
  clock : IntegrableOn J (Ioc 0 (T-s))
  nonneg : ∀ᵐ y ∂volume.restrict (Ioc 0 (T-s)), 0 ≤ J y
  comparison : ∀ k : ℕ, 0 < k → ∀ᶠ n in atTop,
    Payable W u s T n (k*size n) J (E (k*size n) n)
  small : Affordable size (fun r n => accumulated (E r n) (T-s))

variable {E : ℕ → ℕ → ℝ → ℝ}

theorem starting_square (h : P.Limit φ u) (hp : ∀ t ≥ 0, PositiveDensity (u t))
    (hs : 0 ≤ s) (ht : s ≤ T) (he : Window (full b γ) u s T size J E)
    (hsz : Tendsto size atTop atTop)
    (B₀ : ∀ n, Fluctuation.Terminal n) (j : ℕ → ℕ)
    (hj : Fast size (fun n => totalGap b γ u s T n (j n)))
    (hb : Fast size (fun n => ∫ V, tensorDensity (u T) V * (B₀ n).test V)) :
    Fast size (fun n => ∫ V, tensorDensity (u s) V * read P (B₀ n) T s (j n) V) := by
  let p := fun n t => traceMoment P (B₀ n) (j n) u T (t+s)
  have hh : Fast size (fun n => p n (T-s)) := by
    refine hb.mono ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    unfold p
    rw [sub_add_cancel]
    exact final_le hn (hp T (hs.trans ht)) P (B₀ n) (j n)
  have hu : Fast size (fun n => p n 0) := by
    refine propagate_fast (K := 0) (J := accumulated J) (T := T-s) (probeSeq := p)
      hsz ?_ (he.small.add_fast hj) hh le_rfl (sub_nonneg.mpr ht)
    intro k hk
    filter_upwards [eventually_ge_atTop 2,he.comparison k hk] with n hn hi
    simp only [mul_zero,zero_mul,add_zero]
    exact moment_chain h hp hs ht hn (B₀ n) (j n) _ he.clock he.nonneg hi
  refine square_fast hu ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  unfold p
  rw [zero_add,read_eq hn ht (hp s hs)]
  exact read_jensen (hp s hs) (read_subunit P (B₀ n) (j n) hn ht)

theorem advance (h : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hp : ∀ t ≥ 0, PositiveDensity (u t)) (hs : 0 ≤ s) (ht : s ≤ T)
    (he : Window (full b γ) u s T size J E) (hsz : Tendsto size atTop atTop)
    (hd : EntropyAt (fun n => particles hf P.base.folded P.soft n s) (u s) size)
    (B₀ : ∀ n, Fluctuation.Terminal n)
    (hb : Fast size (fun n => ∫ V, tensorDensity (u T) V * (B₀ n).test V)) :
    Tendsto (fun n => ⟪particles hf P.base.folded P.soft n T,(B₀ n).test⟫_ℝ) atTop (𝓝 0) := by
  obtain ⟨j,hj,hj'⟩ := Restart.select h hf B₀ hs ht size
  obtain ⟨K,hK⟩ := hd
  have hq := starting_square h hp hs ht he hsz B₀ j hj hb
  have hu := change_law (U := fun n => particles hf P.base.folded P.soft n s)
    hsz K ((hK.and (eventually_ge_atTop 2)).mono fun n hn =>
      ⟨hn.1.1,read_subunit P (B₀ n) (j n) hn.2 ht,hn.1.2⟩) hq
  simpa only [sub_sub_cancel,sub_zero] using hu.sub hj'

end Continuation.Fluctuation.Dissipative
end FengWangKac.Boltzmann
