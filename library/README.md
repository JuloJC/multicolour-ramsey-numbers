# Library of the Atelier Ramsey

The program and the data that produce the bounds of the Atlas, so that the Atlas can be reproduced and updated.

| File | Content |
| --- | --- |
| `Atelier_Ramsey.cpp` | The planner: a single C++ file (Visual C++ or `g++ -O2 -pthread -o atelier Atelier_Ramsey.cpp`). It contains the library of bricks and the published records it compares with. Comments and messages are in French. |
| `Atome_Modele.txt` | The same library as a readable text file: all atoms, templates and shifted templates, each with a comment line giving its size and source. The format is described in the header of the file. To add atoms to a running copy of the program, rename it `atomes.txt` and place it next to the program. |

Useful commands:

```bash
./atelier plan 3,4,5,5              # best construction known to the library for R(3,4,5,5), with the comparison with published records
./atelier suite 3,4,5,5 row.txt     # writes the first row of the linear colouring (only when the construction is linear)
./atelier bloc 3,4,5,6              # writes the linear starting block when the construction ends with quadruplings
```

The program prints in the plan which bricks it uses and whether they are ours; the Atlas is the result of running `plan` on all 6,426 parameter sets and comparing with the published values.
