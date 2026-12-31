/* Generated from shell.json by emit_policy.py. Zero pads unused slots. */
static const uint8_t options[][4] = {
    {50, 51},
    {50, 51, 56},
    {50, 51, 56, 57},
    {51, 57},
    {51, 52},
    {51, 52, 57},
    {52, 53},
    {53, 54, 58},
    {54, 55, 59},
    {54, 55, 60},
    {56, 60, 61, 64},
    {56, 57, 61},
    {56, 57, 65},
    {56, 57},
    {56, 57, 61},
    {56, 57},
    {56, 57, 61},
    {57, 62, 65},
    {57, 62},
    {57, 58, 62},
    {57, 58},
    {58, 63},
    {58, 63, 64},
};
static unsigned leaf(int peak, int runner) {
    if (peak <= 6848) {
        if (peak <= 5472) {
            if (peak <= 4784) {
                if (peak <= 4440) {
                    if (peak <= 4268) {
                        return 0;
                    }
                    if (peak <= 4354) {
                        if (peak <= 4311) {
                            return 1;
                        }
                        return 2;
                    }
                    return 3;
                }
                if (peak <= 4612) {
                    return 4;
                }
                return 5;
            }
            if (peak <= 5128) {
                return 6;
            }
            return 7;
        }
        if (peak <= 6160) {
            if (peak <= 5816) {
                return 8;
            }
            return 9;
        }
        if (peak <= 6504) {
            return 10;
        }
        if (peak <= 6676) {
            return 11;
        }
        return 12;
    }
    if (peak <= 7520) {
        if (peak <= 7184) {
            if (peak <= 7016) {
                if (peak <= 6932) {
                    if (peak <= 6890) {
                        if (runner <= 3024) {
                            return 13;
                        }
                        return 14;
                    }
                    if (runner <= 3024) {
                        return 15;
                    }
                    return 16;
                }
                return 17;
            }
            return 18;
        }
        return 19;
    }
    if (peak <= 7856) {
        if (peak <= 7688) {
            return 20;
        }
        return 21;
    }
    return 22;
}
